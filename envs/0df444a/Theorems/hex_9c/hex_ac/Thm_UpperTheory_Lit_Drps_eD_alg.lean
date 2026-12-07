-- Prove2me | Theorems.hex_9c.hex_ac.Thm_UpperTheory_Lit_Drps_eD_alg
-- name    : UpperTheory.Lit.Drps.eD_alg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:46:24.367622+00:00
-- url     : https://prove2.me/theorems/9cac0cc4-49fb-53af-bea5-527f8f304095
-- title:
--   Drps: e D alg
-- statement:
--   The Drps construction uses the e D alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/TiltedDrinfeld/Bridge.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/TiltedDrinfeld/Bridge.lean#L17-L18

import Definitions.hex_60.hex_9b.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_TiltedDrinfeld_LinearIndepOnOfInvariant
import Definitions.hex_a3.hex_90.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_TiltedDrinfeld_ExistsBeta
import Definitions.hex_44.hex_20.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_LocalComparison_LocTied6
import Definitions.hex_f1.hex_ec.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_TiltedDrinfeld_Bridge
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Drps
open DeRhamPotentiallySemistable.DRPst
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P}

theorem UpperTheory.Lit.Drps.eD_alg (T : LocTied6 l P AI) (q : ℚ_[l]) : T.eD (algebraMap ℚ_[l] P.R.BdR q) = qQ l q := by sorry
