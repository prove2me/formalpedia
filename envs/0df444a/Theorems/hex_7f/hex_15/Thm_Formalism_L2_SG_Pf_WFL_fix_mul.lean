-- Prove2me | Theorems.hex_7f.hex_15.Thm_Formalism_L2_SG_Pf_WFL_fix_mul
-- name    : Formalism.L2.SG.Pf.WFL.fix_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T08:23:52.27999+00:00
-- url     : https://prove2.me/theorems/7f150979-4d00-5b9c-8d30-3118dea522a0
-- title:
--   WFL: fix mul
-- statement:
--   The WFL construction uses the fix mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/QuotRaw.lean#L79-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/QuotRaw.lean#L79-L86

import Mathlib
import Definitions.hex_42.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselLevi
import Definitions.hex_72.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SCompact
import Definitions.hex_3c.hex_6c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_QuotRaw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.CayleySignature
open Formalism.L2.SG.SplitPrimeNormLemmas
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.WFL
variable {k r : ℕ}

theorem Formalism.L2.SG.Pf.WFL.fix_mul {n : ℕ} {ε : Fin n → Bool} {e f : Fin r → Fin n → ℂ} {z : Fin n → ℂ} {a b : Formalism.REAL.UJ ε}
    (ha : (∀ c, uMat a *ᵥ e c = e c) ∧ (∀ c, uMat a *ᵥ f c = f c) ∧ uMat a *ᵥ z = z)
    (hb : (∀ c, uMat b *ᵥ e c = e c) ∧ (∀ c, uMat b *ᵥ f c = f c) ∧ uMat b *ᵥ z = z) :
    (∀ c, uMat (a * b) *ᵥ e c = e c) ∧ (∀ c, uMat (a * b) *ᵥ f c = f c) ∧ uMat (a * b) *ᵥ z = z := by sorry
