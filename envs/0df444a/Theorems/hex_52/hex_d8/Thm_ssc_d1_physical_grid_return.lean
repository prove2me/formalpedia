-- Prove2me | Theorems.hex_52.hex_d8.Thm_ssc_d1_physical_grid_return
-- name    : ssc_d1_physical_grid_return
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:17:40.889041+00:00
-- url     : https://prove2.me/theorems/52d82a0a-ea8f-522f-9ce9-9f774295eed6
-- title:
--   Reconstruction from the encoded grid
-- statement:
--   At each precision the point table in physical order yields the requested parent contraction after reconstruction.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), computational ingredients of the contraction theorem and its Boolean specialization. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_44.hex_37.Def_SscGridReference
open Ssc Ssc.D1

theorem ssc_d1_physical_grid_return {f : Polynomial ℤ} (mon : f.Monic) (irr : Irreducible (f.map (Int.castRingHom (ZMod 2))))
    {d k : ℕ} (dim : f.natDegree=d+1) (w : Fin (d+1)→Bool)
    (coef : ∀v (j : Fin (d+1)),(RingCode.bitVector (p:=v) w).get j=(f.coeff j.val:ZMod (2^v)))
    (G : PortNetwork (integralTower f (k+1))) (P : CallPlacement G) (p : ℕ) (hp : 0<p)
    (enough : G.edges*(2*2^P.a-1)<2^(d+1)) :
    let low := fun v=>RingCode.bitVector (p:=v) w
    let child := fun (H : PortNetwork (integralTower f (k+1))) (_ : H.edges<G.edges) v=>
      RingCode.encodeTower d k mon v (towerTransfer (residueHom v) f (k+1) H.value)
    let v := nodePrecision P.u G.edges p (a:=P.a)
    ∀ raw : ℕ→ℕ→List Bool,(∀(t : Grid P.a) z,raw t.val (WordOrder.rank z)=
      (TapeCodec.block d k (v t)).write (P.blockSample mon low p child t z)) →
    SampleCache.recover (2^(P.a+1)) (packetCenter P.a).val P.u ((3*G.edges+P.u-1)/P.u) p (k+1) (List.ofFn w)
      (GridReference.table (d+1) (k+1) (2^(P.a+1)) (2^(d+1)) (fun i=>v (i:Grid P.a)) raw)=
      (TapeCodec.block d k p).write (RingCode.encodeTower d k mon p (towerTransfer (residueHom p) f (k+1) G.value)) := by sorry
