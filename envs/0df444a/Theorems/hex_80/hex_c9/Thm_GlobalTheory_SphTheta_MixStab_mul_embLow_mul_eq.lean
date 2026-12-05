-- Prove2me | Theorems.hex_80.hex_c9.Thm_GlobalTheory_SphTheta_MixStab_mul_embLow_mul_eq
-- name    : GlobalTheory.SphTheta.MixStab.mul_embLow_mul_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:02:23.285391+00:00
-- url     : https://prove2.me/theorems/80c9a894-f6e4-55d9-8228-cdeace9f4392
-- title:
--   Mix Stab: mul emb Low mul eq
-- statement:
--   The Mix Stab construction uses the mul emb Low mul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryBorelPreservesMixedModelLatticeLowerBlock.lean#L60-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryBorelPreservesMixedModelLatticeLowerBlock.lean#L60-L71

import Mathlib
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPairingSingleNe
import Definitions.hex_01.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryBorelPreservesMixedModelLatticeLowerBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.UG GlobalTheory.Hk3 GlobalTheory.FinWeil GlobalTheory.SphTheta ValuativeRel Classical
open GlobalTheory.LFun (HasSatU IsSatVecU heckeVec)
open GlobalTheory.LGrp (bcParam extProd)
open GlobalTheory.WeilM (UG IsQuad Darboux symp sbClass SB IsWeilB IsWeilPair TestClass schr dbl diagCols)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalThetaInertPlace (str chi IsUnramAdd)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SphTheta GlobalTheory.SphTheta.MixStab
variable {L : Type} [Field L]

theorem GlobalTheory.SphTheta.MixStab.mul_embLow_mul_eq {n' n : ℕ} (A : Matrix (Fin n') (Fin n') L) (B : Matrix (Fin n) (Fin n) L)
    (hB : ∀ i j : Fin n, j < i → B i j = 0) (z : Matrix (Fin (n' / 2)) (Fin (n / 2)) L) (r : Fin n') (c : Fin n)
    (h : n' - n' / 2 ≤ r.1 ∨ c.1 < n - n / 2) :
    (A * embLow n' n z * B) r c = embLow n' n (lowBlock A * z * lowBlock B) r c := by sorry
