-- Prove2me | Theorems.hex_c6.hex_46.Thm_P2M_LateralTheory_EtaleFoundations_GenIsoSurjPf_loc_and__cd8dcc05c0c7
-- name    : P2M_LateralTheory_EtaleFoundations_GenIsoSurjPf_loc_and__cd8dcc05c0c7
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T21:31:43.037026+00:00
-- url     : https://prove2.me/theorems/c646f587-b98f-557a-99a7-89aae3484277
-- title:
--   P2 M Lateral Theory Etale Foundations Gen Iso Surj Pf loc and  cd8dcc05c0c7: P2 M Lateral Theory Etale Foundations Gen Iso Surj Pf loc and  cd8dcc05c0c7
-- statement:
--   The P2 M Lateral Theory Etale Foundations Gen Iso Surj Pf loc and  cd8dcc05c0c7 construction uses the P2 M Lateral Theory Etale Foundations Gen Iso Surj Pf loc and  cd8dcc05c0c7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorPairingSectionsLocallyFiniteSums.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorPairingSectionsLocallyFiniteSums.lean#L33-L37

import Definitions.hex_1c.hex_b3.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistGeneratorMapIsIsoOfInjSurj
import Definitions.hex_56.hex_59.Def_Development_EtaleCohomology_TateTwists_EtaleTensorPairingSectionsLocallyFiniteSums
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.GenIsoSurjPf
variable {R : Type} [CommRing R]

theorem P2M_LateralTheory_EtaleFoundations_GenIsoSurjPf_loc_and__cd8dcc05c0c7 {U : Scheme.{0}} {P Q : ∀ V : Scheme.{0}, (V ⟶ U) → Prop} (hP : Loc U P) (hQ : Loc U Q) :
    Loc U fun V g => P V g ∧ Q V g := by sorry

alias «LateralTheory».«EtaleFoundations».«GenIsoSurjPf».«loc_and'» := P2M_LateralTheory_EtaleFoundations_GenIsoSurjPf_loc_and__cd8dcc05c0c7
