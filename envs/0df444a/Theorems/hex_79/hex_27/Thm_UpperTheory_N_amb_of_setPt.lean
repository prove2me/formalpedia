-- Prove2me | Theorems.hex_79.hex_27.Thm_UpperTheory_N_amb_of_setPt
-- name    : UpperTheory.N.amb_of_setPt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:52:31.668981+00:00
-- url     : https://prove2.me/theorems/7927434e-40fa-586f-8eaf-d34295b22d6c
-- title:
--   N: amb of set Pt
-- statement:
--   The N construction uses the amb of set Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/AmbOfSetPt.lean#L11-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/AmbOfSetPt.lean#L11-L42

import Mathlib
import Definitions.hex_cf.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AmbientSubContinuitySetup
import Definitions.hex_ce.hex_01.Def_Development_AutomorphicArithmetic_ResidueCharacters_AmbOfSetPt
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
open GlobalTheory.NLink.AmbSub
open UpperTheory UpperTheory.N

theorem UpperTheory.N.amb_of_setPt {D : D7} (i : D.nd.Loc) (X : KillingConditions.HubData D) (π : D.nd.X i) (dc : TruncatedSeriesCountingIdentities.Decl D i)
    (hS : SetPt i (X.r i) (X.ρ i) π)
    (hρ : Continuous fun g => ((X.ρ i π g : GL (Fin D.R.r) (D.nd.O i)) : Matrix (Fin D.R.r) (Fin D.R.r) (D.nd.O i))) :
    EmbeddingTypes.ambSub i (X.r i) π dc ∧ EmbeddingTypes.ambCont i (X.r i) (X.ρ i) π ∧ EmbeddingTypes.ColumnH0Vanishing i (X.ρ i) π dc := by sorry
