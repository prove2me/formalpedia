-- Prove2me | Theorems.hex_c9.hex_f4.Thm_LateralTheory_CohomologicalPurity_QisLocalPf_isIso_F_map
-- name    : LateralTheory.CohomologicalPurity.QisLocalPf.isIso_F_map
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:50:07.78914+00:00
-- url     : https://prove2.me/theorems/c9f462f6-2b47-5eb6-bf01-83881860d261
-- title:
--   Qis Local Pf: is Iso F map
-- statement:
--   The Qis Local Pf construction uses the is Iso F map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafQisLocalPf.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafQisLocalPf.lean#L25-L28

import Definitions.hex_0e.hex_bb.Def_Development_EtaleCohomology_CohomologicalPurity_LeafLocCutAug
import Definitions.hex_8f.hex_9b.Def_Development_EtaleCohomology_CohomologicalPurity_LeafQisLocalPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.QisLocalPf
variable (R : Type) [CommRing R]

theorem LateralTheory.CohomologicalPurity.QisLocalPf.isIso_F_map {P Q : Scheme.{0}ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} R)} (g : P ⟶ Q)
    (hi : Presheaf.IsLocallyInjective Scheme.etaleTopology.{0} g)
    (hs : Presheaf.IsLocallySurjective Scheme.etaleTopology.{0} g) : IsIso ((Fsh R).map g) := by sorry
