-- Prove2me | Theorems.hex_d4.hex_98.Thm_GlobalTheory_NewLevelInv_inv_K1G
-- name    : GlobalTheory.NewLevelInv.inv_K1G
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T16:54:14.98733+00:00
-- url     : https://prove2.me/theorems/d4989988-5707-551e-b153-fb23687fdd0c
-- title:
--   New Level Inv: inv K1 G
-- statement:
--   The New Level Inv construction uses the inv K1 G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/NewformTwistNorms/MemKLevOneOfMemK1G.lean#L102-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/NewformTwistNorms/MemKLevOneOfMemK1G.lean#L102-L108

import Mathlib
import Definitions.hex_25.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_Hypotheses2
import Definitions.hex_04.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_CuspSemisimpleReal
import Definitions.hex_32.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_NewformCoefficients_CuspCritAlt
import Definitions.hex_f8.hex_17.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_NewformCoefficients_Places
import Definitions.hex_ce.hex_c3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_GlobFixed
import Definitions.hex_1b.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_NewformTwistNorms_MemKLevOneOfMemK1G
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.Nf CongruenceSubgroup GlobalTheory.CuspRep Neutral.B1 Formalism.L2.Host
open scoped Matrix Manifold UpperHalfPlane
open GlobalTheory GlobalTheory.NewLevelInv
open UpperTheory.V.Af.GlobalFixedVectors Matrix

theorem GlobalTheory.NewLevelInv.inv_K1G : ∀ (M : ℕ) (w : HeightOneSpectrum (𝓞 ℚ)), 1 ≤ M → normV w ∣ M → ∀ φ : TR.Sm ℚ 2, IsOpen {u | TR.finRep ℚ 2 u φ = φ} → (∀ q, q ≠ w → φ ∈ Hi.fixd (UpperTheory.V.Sd.locSm ℚ q) (UpperTheory.V.Sd.K1 q (lev M q))) → φ ∈ Hi.fixd (UpperTheory.V.Sd.locSm ℚ w) (UpperTheory.V.Sd.K1 w 0) → ∀ u ∈ K1G (M / normV w), TR.finRep ℚ 2 u φ = φ := by sorry
