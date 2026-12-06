-- Prove2me | Theorems.hex_cf.hex_b3.Thm_ssc_d1_machine_packet_vertex
-- name    : ssc_d1_machine_packet_vertex
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:11:53.734268+00:00
-- url     : https://prove2.me/theorems/cfb3ab3d-87a7-5224-8d5d-ef3826317c2d
-- title:
--   Evaluate a packet vertex from its record
-- statement:
--   The same machine gets its inputs from the incident edge list, assignment and binary modulus and returns the next vertex cursor.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), computational ingredients of the contraction theorem and its Boolean specialization. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_c1.hex_bd.Def_SscPacketVertex
import Definitions.hex_eb.hex_52.Def_SscModulusSearch

open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.Resources Ssc.StackCode Ssc.StackCode.Workflow
open OAI.Algorithms.SubexponentialSAT

theorem ssc_d1_machine_packet_vertex : ∃ D : ℕ,
    ∀ {d k l r n} (p q m : ℕ) (word : Fin (d+1)→Bool) (mon : (wordPolynomial (R:=ℤ) word).Monic)
    (T : PacketTable (SampleBlock d k (p+1)) m) (ports : List (Fin n)) (x : Fin n→Bool)
    (tail : List Bool) (s : Store PacketInstall.Size) (B : ℕ),
    let f := wordPolynomial (R:=ℤ) word
    let low := RingCode.bitVector (p:=p+1) word
    let ops := RingCode.tower (t:=k) (p+1) low
    let one := RingCode.towerScalar (t:=k) low 1
    let tag := VertexRecord.packet (l:=l) (r:=r) (p+1) m T
    let value := freezeEntry mon (k+1) (p+1) (RingCode.decodeTower f (p+1) (ops.packetAt one T (ports.map x)))
    2≤B → Fits s B → s (PacketInstall.caller 0)=tag.withPorts ports++tail →
    s (PacketInstall.caller 1)=List.ofFn x → s (PacketInstall.caller 8)=List.ofFn word →
    (s (PacketInstall.caller 9)).length=k+1 → (s (PacketInstall.caller 10)).length=q →
    ∃ (t : ℕ) (out : Store PacketInstall.Size), t≤B^D*2^(choiceBits T.rows.length m) ∧
      PacketVertex.routine.Returns (B^D) (ListRegisterProgram.wordStore s) t (ListRegisterProgram.wordStore out) ∧
      PacketVertex.Result s out tail ((TapeCodec.block d k q).write
        (RingCode.encodeTower d k mon q (towerTransfer (residueHom q) f (k+1) value))) := by sorry
