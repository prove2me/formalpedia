-- Prove2me | Theorems.hex_cb.hex_cf.Thm_GlobalTheory_AdIsomImage_inv_mul_mulVec
-- name    : GlobalTheory.AdIsomImage.inv_mul_mulVec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:51:47.501002+00:00
-- url     : https://prove2.me/theorems/cbcf84af-d0bc-5270-8fd5-d193916779f3
-- title:
--   Ad Isom Image: inv mul mul Vec
-- statement:
--   The Ad Isom Image construction uses the inv mul mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SelfDualLatticeImageAdelicUnitary.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SelfDualLatticeImageAdelicUnitary.lean#L22-L24

import Mathlib
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_03.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SelfDualLatticeImageAdelicUnitary
import Theorems.hex_e2.hex_29.Thm_Formalism_DivisionValues_OperatorNormFrames_inv_mul_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Lev Formalism.IndefR.Links Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
open Formalism.IndefR.Datum (IsSelfDualC)
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents GlobalTheory.AdIsom
open scoped TensorProduct
open GlobalTheory GlobalTheory.AdIsomImage
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.NormSum.AdLattice (lat)
variable {A : Type} [CommRing A] {n : ℕ}

theorem GlobalTheory.AdIsomImage.inv_mul_mulVec (g β : GL (Fin n) A) (y : Fin n → A) :
    ((g * β)⁻¹).val *ᵥ y = (β⁻¹).val *ᵥ ((g⁻¹).val *ᵥ y) := by sorry
