-- Prove2me | Theorems.hex_7c.hex_c1.Thm_GlobalTheory_TameRecPlace_one_lt_normV
-- name    : GlobalTheory.TameRecPlace.one_lt_normV
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:03:11.889698+00:00
-- url     : https://prove2.me/theorems/7cc11813-fc62-57fb-9176-ffdfd76c18bf
-- title:
--   Tame Rec Place: one lt norm V
-- statement:
--   The Tame Rec Place construction uses the one lt norm V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TameEisensteinExtensionUniqueTotallyRamifiedPlac.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TameEisensteinExtensionUniqueTotallyRamifiedPlac.lean#L28-L31

import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_39.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TameEisensteinExtensionUniqueTotallyRamifiedPlac
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.HeckeGal
noncomputable section
open GlobalTheory GlobalTheory.TameRecPlace

theorem GlobalTheory.TameRecPlace.one_lt_normV {E : Type} [Field E] [NumberField E] (v : HeightOneSpectrum (𝓞 E)) : 1 < normV v := by sorry
