-- Prove2me | Theorems.hex_85.hex_e3.Thm_GlobalTheory_NLink_admissible_table_of_conclusion
-- name    : GlobalTheory.NLink.admissible_table_of_conclusion
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T04:34:34.980629+00:00
-- url     : https://prove2.me/theorems/85e3349e-647b-529e-a43a-59c6389092c4
-- title:
--   NLink: admissible table of conclusion
-- statement:
--   The NLink construction uses the admissible table of conclusion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleTableOfLocalBounds.lean#L37-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleTableOfLocalBounds.lean#L37-L113

import Mathlib
import Definitions.hex_a0.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoThreeFamily
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_47.hex_15.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsFurtherMore
import Definitions.hex_e2.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleTableOfLocalBounds
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
noncomputable section
open GlobalTheory.NLink.Adm4Tab

theorem GlobalTheory.NLink.admissible_table_of_conclusion : ∀ (D : D7) (L : SizeData₂ D) (P : ParameterChoice' D L) (X : KillingConditions.HubData D) (C : ℝ) (tf : TwistedPlaces.Tab L),
    Concl L P X C → (∀ i, TwistedPlaces.TwLoc D i → (D.nd.l i ∈ D.host.small ∨ D.nd.l i = 3) → ∀ π ∈ D.nd.Zgood i,
      Bd X.ρ i π (TwistedPlaces.sumOver D (D.nd.l i) (tf.len i) + tf.BB i)) → TwistedPlaces.ArchimedeanSignatureMatching L (tab L X tf C) := by sorry
