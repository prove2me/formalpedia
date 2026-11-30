-- Prove2me | Theorems.hex_c0.hex_37.Thm_Formalism_L2_NC_chi_ram_Q_of_tw
-- name    : Formalism.L2.NC.chi_ram_Q_of_tw
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:58:43.132847+00:00
-- url     : https://prove2.me/theorems/c0377ba4-029b-55a4-a4b1-6befa265b517
-- title:
--   NC: chi ram Q of tw
-- statement:
--   The NC construction uses the chi ram Q of tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/RingSpecSidedEmbeddingFixedField.lean#L172-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/RingSpecSidedEmbeddingFixedField.lean#L172-L196

import Definitions.hex_e7.hex_0e.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_ChiDefs
import Definitions.hex_2c.hex_5b.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RingSpecSidedEmbeddingFixedField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.NC

theorem Formalism.L2.NC.chi_ram_Q_of_tw (D : D7) (i : D.nd.Loc) (v : HeightOneSpectrum (𝓞 D.host.E)) (hv : v ∈ D.nd.Q i) :
    ∃ g ∈ Ine (F := D.host.E) (D.nd.plOm.1 v), D.nd.chi i 1 g ≠ 1 := by sorry
