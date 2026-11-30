-- Prove2me | Theorems.hex_9d.hex_e1.Thm_Section5DecoderLayout_records_disjoint
-- name    : Section5DecoderLayout.records_disjoint
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-11-26T19:56:52.385453+00:00
-- url     : https://prove2.me/theorems/9de1e236-05da-520b-8cbd-932d99962dc5
-- title:
--   Disjointness of canonical decoder column records
-- statement:
--   For any natural layout parameters N,K,b,f, let records_j embed the score and complex column payload of column j into the canonical decoder wires. Distinct column records are disjoint: $$i\ne j\implies\forall e,g:\ \operatorname{records}_i(e)\ne\operatorname{records}_j(g).$$
-- source:
--   Original auxiliary result supporting Krivcenko, Nguyen and de Wolf, Fast Quantum Algorithms for Learning Linear Threshold Functions, https://arxiv.org/html/2609.40331v3, Section 5; this metadata does not claim the paper states this auxiliary lemma verbatim. Exact formalization: Solutions/Section5DecoderLayoutLaws.lean, lines 60–61.

import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Definitions.hex_35.hex_07.Def_QAlgorithms_Defs_Gates
import Definitions.hex_62.hex_f1.Def_QuantumLTF_Example_HermiteModel
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex
import Definitions.hex_6b.hex_66.Def_QuantumLTF_Membership_Supplement_band1D53
import Definitions.hex_c8.hex_04.Def_QuantumLTF_Membership_Supplement_bandKet
import Definitions.hex_0c.hex_22.Def_QuantumLTF_Membership_Supplement_bandWeight
import Definitions.hex_d2.hex_05.Def_QuantumLTF_Membership_Supplement_bitonicTrace54
import Definitions.hex_7c.hex_03.Def_QuantumLTF_Membership_Supplement_hermCoeff
import Definitions.hex_c2.hex_8b.Def_QuantumLTF_Membership_Supplement_lcgSym54ArithV2
import Definitions.hex_94.hex_db.Def_QuantumLTF_Membership_Supplement_projDist
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_70.hex_63.Def_QuantumLTF_Membership_Supplement_thm410_router_blocks
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_9f.hex_3c.Def_QuantumLTF_Membership_disagree
import Definitions.hex_ef.hex_a0.Def_QuantumLTF_Membership_flatReg
import Definitions.hex_94.hex_b3.Def_QuantumLTF_Membership_fpVal
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Definitions.hex_2c.hex_49.Def_QuantumLTF_Membership_ltf
import Definitions.hex_6f.hex_de.Def_QuantumLTF_Membership_readFp
import Definitions.hex_47.hex_25.Def_QuantumLTF_Membership_splitReg
import Definitions.hex_9c.hex_cc.Def_Section5Verified_Section5DecoderLayout
import Definitions.hex_8b.hex_da.Def_Section5Verified_Section5DecoderLayoutLaws
import Mathlib
import Theorems.hex_7b.hex_87.Thm_Section5DecoderLayout_records_columnLabel
set_option autoImplicit false
open QAlgorithms QuantumLTF.Membership Thm49Primitives Thm410Router
open QuantumLTF.Membership.Supplement.LcgSym54
namespace Section5DecoderLayout
end Section5DecoderLayout
open Section5DecoderLayout

theorem Section5DecoderLayout.records_disjoint {N K b f : ℕ} (i j : Fin (N+1)) (hij : i ≠ j) :
    ∀ e g, Section5DecoderLayout.records (K:=K) (b:=b) (f:=f) i e ≠ Section5DecoderLayout.records j g := by sorry
