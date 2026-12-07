-- Prove2me | Theorems.hex_93.hex_f3.Thm_GlobalTheory_UseLoc_Cases_locOC_chiRatO_apply
-- name    : GlobalTheory.UseLoc.Cases.locOC_chiRatO_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:40:12.187529+00:00
-- url     : https://prove2.me/theorems/93f3546a-9deb-5b68-b54c-e8e6fd849a1c
-- title:
--   Cases: loc OC chi Rat O apply
-- statement:
--   The Cases construction uses the loc OC chi Rat O apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTwistedCharacterCocycleOfTorsionLocalCocyc.lean#L111-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTwistedCharacterCocycleOfTorsionLocalCocyc.lean#L111-L114

import Mathlib
import Definitions.hex_ab.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftQMk
import Definitions.hex_18.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstOneMem
import Definitions.hex_a9.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTwistedCharacterCocycleOfTorsionLocalCocyc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pass GlobalTheory.Cut GlobalTheory.UseLoc Module TensorProduct GlobalTheory.UseLoc.Cases
noncomputable section
open GlobalTheory GlobalTheory.UseLoc GlobalTheory.UseLoc.Cases
variable {D : D7} {i : D.nd.Loc} {w : HeightOneSpectrum (𝓞 D.host.E)} {hw : w ∈ placesOver D.host.E (D.nd.l i)}

theorem GlobalTheory.UseLoc.Cases.locOC_chiRatO_apply (C : TruncatedSeriesCountingIdentities.CoefExt D i w hw) (c : ℕ) (g : Br.G D.nbr i w hw) :
    locOC C (chiRatO D.nd i c) g 0 0 =
      ((chiOC C (chiU D.nd i c * (chiU D.nd i 1)⁻¹) g : (↥(OL C.LL))ˣ) : ↥(OL C.LL)) := by sorry
