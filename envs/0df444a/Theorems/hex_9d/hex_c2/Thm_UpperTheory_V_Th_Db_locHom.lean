-- Prove2me | Theorems.hex_9d.hex_c2.Thm_UpperTheory_V_Th_Db_locHom
-- name    : UpperTheory.V.Th.Db.locHom
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T16:08:55.829619+00:00
-- url     : https://prove2.me/theorems/9dc232c6-2c70-5fab-9ea4-ac7ddae88373
-- title:
--   Db: loc Hom
-- statement:
--   The Db construction uses the loc Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/MatrixIrreducibility/IrrOfMatIrr.lean#L75-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/MatrixIrreducibility/IrrOfMatIrr.lean#L75-L80

import Definitions.hex_9d.hex_44.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_EveryPointSatisfiesFrameCondition
import Definitions.hex_22.hex_da.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_MatrixIrreducibility_IrrOfMatIrr
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp IsLocalRing UpperTheory.V UpperTheory.V.HV UpperTheory.V.Base
open scoped Matrix
attribute [-instance] UpperTheory.V.Pr.IsCD.toIsDomain UpperTheory.V.Pr.IsCD.toIsDiscreteValuationRing
open UpperTheory UpperTheory.V UpperTheory.V.Th UpperTheory.V.Th.Db

theorem UpperTheory.V.Th.Db.locHom {l : ℕ} [Fact l.Prime] (c : Coef l) (A : Subalgebra c.O (PadicAlgCl l)) [IsDiscreteValuationRing A]
    [Module.Finite c.O A] : IsLocalHom (algebraMap c.O A) := by sorry
