-- Prove2me | Theorems.hex_88.hex_2e.Thm_P2M_GlobalTheory_OpenOmega_cotMap_res_cn__416141d902b9
-- name    : P2M_GlobalTheory_OpenOmega_cotMap_res_cn__416141d902b9
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-17T23:10:27.390488+00:00
-- url     : https://prove2.me/theorems/882e7a64-abcd-534c-ad9c-4c7e01abebae
-- title:
--   P2 M Global Theory Open Omega cot Map res cn  416141d902b9: P2 M Global Theory Open Omega cot Map res cn  416141d902b9
-- statement:
--   The P2 M Global Theory Open Omega cot Map res cn  416141d902b9 construction uses the P2 M Global Theory Open Omega cot Map res cn  416141d902b9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CotangentTorsionCompatRestriction.lean#L18-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CotangentTorsionCompatRestriction.lean#L18-L35

import Mathlib
import Definitions.hex_a4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpOverFstComp
import Definitions.hex_44.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotangentTorsionCompatRestriction
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
open GlobalTheory.SqZeroPt
open scoped GlobalTheory.SqZeroPt
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.OpenOmega
open GlobalTheory GlobalTheory.OpenOmega

theorem P2M_GlobalTheory_OpenOmega_cotMap_res_cn__416141d902b9 : ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (G : Over (Sp R)) [GrpObj G] (GG : PDivGroup p R) (θ : TorsionMap G GG) (n : ℕ) (hs : PtSurj θ n) (hs' : PtSurj θ (n + 1)), SpecProp θ (n + 1) hs' → ∀ w : Wmod G, cotMap (GG.res n) (cnθ θ (n + 1) hs' w) = cnθ θ n hs w := by sorry

alias «GlobalTheory».«OpenOmega».«cotMap_res_cnθ» := P2M_GlobalTheory_OpenOmega_cotMap_res_cn__416141d902b9
