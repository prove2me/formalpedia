-- Prove2me | Theorems.hex_5c.hex_ba.Thm_UpperTheory_projBundleData_isLocallySurjective_etale
-- name    : UpperTheory.projBundleData_isLocallySurjective_etale
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T00:46:01.376644+00:00
-- url     : https://prove2.me/theorems/5cba7522-1bae-5ca4-b478-0c618e203944
-- title:
--   Upper Theory: proj Bundle Data is Locally Surjective etale
-- statement:
--   The Upper Theory construction uses the proj Bundle Data is Locally Surjective etale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ProjBundleDataIsLocallySurjectiveEtale.lean#L7-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ProjBundleDataIsLocallySurjectiveEtale.lean#L7-L18

import Definitions.hex_93.hex_a6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_LineUnitBunF
import Definitions.hex_4a.hex_c8.Def_Development_AutomorphicArithmetic_WhittakerHecke_ProjBundleDataExistsSimplexOfRel
import Definitions.hex_b9.hex_54.Def_Development_AutomorphicArithmetic_WhittakerHecke_ProjBundleDataIsLocallySurjectiveEtale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CrystallineSemistableComparison CrystallineSemistableComparison.Onto Simplicial UpperTheory.Gal.KunnethLefschetz UpperTheory.Gal.KunnethLefschetz.G

theorem UpperTheory.projBundleData_isLocallySurjective_etale :
    ∀ {T W : Scheme.{0}} {r : T ⟶ W} {d : ℕ} (P : PBData r d),
        Presheaf.IsLocallySurjective Scheme.etaleTopology.{0} (P.pS.app (op ⦋0⦌)) := by sorry
