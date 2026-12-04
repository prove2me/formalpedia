-- Prove2me | Theorems.hex_50.hex_4e.Thm_Formalism_L2_SG_Pf_Carrier_JointQuot_rel_loc
-- name    : Formalism.L2.SG.Pf.Carrier.JointQuot.rel_loc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:36:44.402107+00:00
-- url     : https://prove2.me/theorems/504e8dd6-680d-56cc-bb81-098659602a0e
-- title:
--   Joint Quot: rel loc
-- statement:
--   The Joint Quot construction uses the rel loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierJointQuotStRel.lean#L62-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierJointQuotStRel.lean#L62-L87

import Mathlib
import Definitions.hex_a0.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotRel
import Definitions.hex_5c.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DetUpMatSub
import Definitions.hex_c0.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_InfCut
import Definitions.hex_57.hex_4c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotStRel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal ComplexConjugate
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.JointQuot
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
variable {n r : ℕ} (ε : Fin n → Bool)

theorem Formalism.L2.SG.Pf.Carrier.JointQuot.rel_loc (e f : Fin r → Fin n → ℂ) (z z' : Fin n → ℂ)
    (hfe : ∀ a b, hJ ε (f a) (e b) = if b = a then 1 else 0) (hfz : ∀ a, hJ ε (f a) z = 0)
    (hfz' : ∀ a, hJ ε (f a) z' = 0) (S Si G T : Matrix (Fin n) (Fin n) ℂ)
    (hS : InS e z S) (hSi : InS e z Si) (hSiS : Si * S = 1) (hT : InS e z' T)
    (hadj : ∀ x y, hJ ε x (S *ᵥ y) = hJ ε (Si *ᵥ x) y) (hrel : S * G = G * T)
    (π : Fin (r + 1) → Fin (r + 1)) (hπ : ∀ a, π (π a) = a)
    (hP1 : ∀ c b, RealObj.Zhat ε (fam e z) (fam e z') G c b ≠ 0 ↔ c = π b)
    (hP2 : ∀ k : Fin r, ((π k.succ).val + 1 = (π k.castSucc).val ∧
        RealObj.Zhat ε (fam e z) (fam e z') G (π k.succ) k.succ = - RealObj.Zhat ε (fam e z) (fam e z') G (π k.castSucc) k.castSucc) ∨
        (π k.castSucc).val < (π k.succ).val) :
    ∑ k : Fin r, (rootCoord ε e f z' T k).re = ∑ k : Fin r, (rootCoord ε e f z S k).re := by sorry
