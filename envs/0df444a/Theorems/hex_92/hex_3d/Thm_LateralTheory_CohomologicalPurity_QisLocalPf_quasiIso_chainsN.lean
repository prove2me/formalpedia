-- Prove2me | Theorems.hex_92.hex_3d.Thm_LateralTheory_CohomologicalPurity_QisLocalPf_quasiIso_chainsN
-- name    : LateralTheory.CohomologicalPurity.QisLocalPf.quasiIso_chainsN
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:50:08.768974+00:00
-- url     : https://prove2.me/theorems/923d5a09-432f-59b7-82d6-7acc12a45063
-- title:
--   Qis Local Pf: quasi Iso chains N
-- statement:
--   The Qis Local Pf construction uses the quasi Iso chains N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafQisLocalPf.lean#L39-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafQisLocalPf.lean#L39-L55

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

theorem LateralTheory.CohomologicalPurity.QisLocalPf.quasiIso_chainsN {E E' : Spc} (f : E ⟶ E')
    (hi : ∀ n, Presheaf.IsLocallyInjective Scheme.etaleTopology.{0} (HomologicalComplex.homologyMap ((TubeCut.chainsP R).map f) n))
    (hs : ∀ n, Presheaf.IsLocallySurjective Scheme.etaleTopology.{0} (HomologicalComplex.homologyMap ((TubeCut.chainsP R).map f) n)) :
    QuasiIso ((chainsN R).map f) := by sorry
