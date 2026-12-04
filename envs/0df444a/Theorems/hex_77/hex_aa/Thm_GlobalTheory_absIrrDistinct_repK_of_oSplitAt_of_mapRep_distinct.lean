-- Prove2me | Theorems.hex_77.hex_aa.Thm_GlobalTheory_absIrrDistinct_repK_of_oSplitAt_of_mapRep_distinct
-- name    : GlobalTheory.absIrrDistinct_repK_of_oSplitAt_of_mapRep_distinct
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:38:01.424651+00:00
-- url     : https://prove2.me/theorems/77aae2a4-24ac-4593-beeb-5c46a023eeac
-- title:
--   Global Theory: abs Irr Distinct rep K of o Split At of map Rep distinct
-- statement:
--   The Global Theory construction uses the abs Irr Distinct rep K of o Split At of map Rep distinct property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AbsIrrDistinctConstituentsAfterExtension.lean#L7-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AbsIrrDistinctConstituentsAfterExtension.lean#L7-L9

import Definitions.hex_b8.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SplitRep
import Definitions.hex_a6.hex_77.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsIrrDistinctOfSsOfAbsIrrOfMapRepDistinctStatement
import Definitions.hex_41.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsIrrDistinctConstituentsAfterExtension
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory

theorem GlobalTheory.absIrrDistinct_repK_of_oSplitAt_of_mapRep_distinct : ∀ (D : D7) (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))), GlobalTheory.SplitCoef.OSplitAt D i → GoodR D.nd i r → ∀ (K' : Type) [Field K'] (f : Kf D.nd i →+* K'), (∀ x W₁ W₂, IsIrrSub (mapRep (f.comp (algebraMap (D.nd.O i) (Kf D.nd i))) (r x)) W₁ → IsIrrSub (mapRep (f.comp (algebraMap (D.nd.O i) (Kf D.nd i))) (r x)) W₂ → W₁ ⊓ W₂ = ⊥ → ¬ IsoSub (mapRep (f.comp (algebraMap (D.nd.O i) (Kf D.nd i))) (r x)) W₁ W₂) → ∀ x, AbsIrrDistinct (repK D.nd i r x) := by sorry
