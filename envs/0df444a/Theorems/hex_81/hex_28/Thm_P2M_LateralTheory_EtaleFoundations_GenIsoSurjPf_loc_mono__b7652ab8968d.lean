-- Prove2me | Theorems.hex_81.hex_28.Thm_P2M_LateralTheory_EtaleFoundations_GenIsoSurjPf_loc_mono__b7652ab8968d
-- name    : P2M_LateralTheory_EtaleFoundations_GenIsoSurjPf_loc_mono__b7652ab8968d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:31:40.696006+00:00
-- url     : https://prove2.me/theorems/8128f6e4-553f-57fc-9e78-bbd73a4107c8
-- title:
--   P2 M Lateral Theory Etale Foundations Gen Iso Surj Pf loc mono  b7652ab8968d: P2 M Lateral Theory Etale Foundations Gen Iso Surj Pf loc mono  b7652ab8968d
-- statement:
--   The P2 M Lateral Theory Etale Foundations Gen Iso Surj Pf loc mono  b7652ab8968d construction uses the P2 M Lateral Theory Etale Foundations Gen Iso Surj Pf loc mono  b7652ab8968d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorPairingSectionsLocallyFiniteSums.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorPairingSectionsLocallyFiniteSums.lean#L25-L28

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

theorem P2M_LateralTheory_EtaleFoundations_GenIsoSurjPf_loc_mono__b7652ab8968d {U : Scheme.{0}} {P Q : ∀ V : Scheme.{0}, (V ⟶ U) → Prop} (hP : Loc U P)
    (h : ∀ V g, P V g → Q V g) : Loc U Q := by sorry

alias «LateralTheory».«EtaleFoundations».«GenIsoSurjPf».«loc_mono'» := P2M_LateralTheory_EtaleFoundations_GenIsoSurjPf_loc_mono__b7652ab8968d
