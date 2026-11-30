-- Prove2me | Theorems.hex_80.hex_98.Thm_Formalism_MainNotions_ThetaNormsAndLinks_emb_HomI
-- name    : Formalism.MainNotions.ThetaNormsAndLinks.emb_HomI
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:01:58.250777+00:00
-- url     : https://prove2.me/theorems/80985eea-f7ce-5b79-8e2c-8fd922dd535c
-- title:
--   Theta Norms And Links: emb Hom I
-- statement:
--   The Theta Norms And Links construction uses the emb Hom I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ThetaNormsAndLinks.lean#L662-L665
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ThetaNormsAndLinks.lean#L662-L665

import Mathlib
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ThetaNormsAndLinks
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open scoped TensorProduct
attribute [instance] QPack.rA QPack.aT QPack.mT QPack.aM QPack.mM
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (W : WeightAlgebra.PJ D B P j)

theorem Formalism.MainNotions.ThetaNormsAndLinks.emb_HomI {w : WeightFamilies.Wt D j} {N : Submodule (𝓞 B.KO) (B.Cusp j w)} (hN : N ≤ B.Mlat j w) {f : W.Forms}
    (hf : f ∈ W.emb w N) : HomI W f := by sorry
