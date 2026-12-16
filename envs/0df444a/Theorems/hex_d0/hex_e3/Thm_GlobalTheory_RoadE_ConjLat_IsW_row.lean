-- Prove2me | Theorems.hex_d0.hex_e3.Thm_GlobalTheory_RoadE_ConjLat_IsW_row
-- name    : GlobalTheory.RoadE.ConjLat.IsW.row
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:24:33.23638+00:00
-- url     : https://prove2.me/theorems/d0e3b091-32a5-5da2-ab45-a7444f98e7dd
-- title:
--   Is W: row
-- statement:
--   The Is W construction uses the row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistLattice.lean#L66-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistLattice.lean#L66-L88

import Mathlib
import Definitions.hex_db.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemPass
import Definitions.hex_8e.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTrSelf
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_64.hex_f7.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModDefs
import Definitions.hex_0e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeDecompositionOfIdeleApprox
import Definitions.hex_af.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistLattice
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.HilbFam GlobalTheory.WpFam GlobalTheory.QFam ReciprocityTheory.ChartRestriction.L1
open scoped UpperHalfPlane nonZeroDivisors Matrix
set_option autoImplicit false
open GlobalTheory GlobalTheory.RoadE GlobalTheory.RoadE.ConjLat
variable {K : Type} [Field K] [NumberField K]
variable {t : (Af K)ˣ} {θ κ₁ κ₂ : K}

theorem GlobalTheory.RoadE.ConjLat.IsW.row (hO : ∀ z : K, algebraMap K (Af K) z ∈ intA K ↔ ∃ a b : ℤ, z = a * θ + b)
    (hI : ∀ a b : ℤ, (a : K) * θ + b = 0 → a = 0 ∧ b = 0)
    {D : ℕ} (hD : D ≠ 0) {W : Matrix (Fin 2) (Fin 2) ℤ} (h : IsW t θ κ₁ κ₂ D W) {p q r s : ℤ} {w : Af K} (hw : w ∈ intA K)
    (e : (t : Af K) * algebraMap K (Af K) (p * κ₁ + q * κ₂) = algebraMap K (Af K) (r * θ + s) + D * w) :
    ((p * W 0 0 + q * W 1 0 : ℤ) : ZMod D) = r ∧ ((p * W 0 1 + q * W 1 1 : ℤ) : ZMod D) = s := by sorry
