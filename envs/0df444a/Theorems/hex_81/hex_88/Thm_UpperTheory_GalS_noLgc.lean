-- Prove2me | Theorems.hex_81.hex_88.Thm_UpperTheory_GalS_noLgc
-- name    : UpperTheory.GalS.noLgc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:44:50.221533+00:00
-- url     : https://prove2.me/theorems/81880fa1-971b-5c2c-ad5c-4b8a214e8cb1
-- title:
--   Gal S: no Lgc
-- statement:
--   The Gal S construction uses the no Lgc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/HubXTypePrimeConditions.lean#L11-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/HubXTypePrimeConditions.lean#L11-L11

import Definitions.hex_c0.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HubXTypePrimeConditions
import Definitions.hex_87.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalGlobalCompatibilityAllStatement
import Definitions.hex_ca.hex_ed.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_TrivialLocalCondition
import Definitions.hex_ba.hex_6e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_HubXTypePrimeConditions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
open UpperTheory UpperTheory.GalS

theorem UpperTheory.GalS.noLgc : ∀ D : D7, SumRepresentations.tie0 D → SumRepresentations.adm1 D → SumRepresentations.adm2 D → SumRepresentations.adm5 D → NoCondition D := by sorry
