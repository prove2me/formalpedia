-- Prove2me | Theorems.hex_5d.hex_fe.Thm_GlobalTheory_UseLoc_Cases_ReadC_entry_ratio
-- name    : GlobalTheory.UseLoc.Cases.ReadC.entry_ratio
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:41:29.472413+00:00
-- url     : https://prove2.me/theorems/5dfe863d-682d-5696-b334-295cde999465
-- title:
--   Read C: entry ratio
-- statement:
--   The Read C construction uses the entry ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsCoboundaryReadOfTwistedCharacterCoboundary.lean#L87-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsCoboundaryReadOfTwistedCharacterCoboundary.lean#L87-L89

import Mathlib
import Definitions.hex_ab.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftQMk
import Definitions.hex_18.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstOneMem
import Definitions.hex_15.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCoboundaryReadOfTwistedCharacterCoboundary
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
open GlobalTheory GlobalTheory.UseLoc GlobalTheory.UseLoc.Cases GlobalTheory.UseLoc.Cases.ReadC
variable {D : D7} {i : D.nd.Loc} {w : HeightOneSpectrum (𝓞 D.host.E)} {hw : w ∈ placesOver D.host.E (D.nd.l i)}

theorem GlobalTheory.UseLoc.Cases.ReadC.entry_ratio (C : TruncatedSeriesCountingIdentities.CoefExt D i w hw) (θ : Br.G D.nbr i w hw →* (↥(OL C.LL))ˣ) (c : ℕ) (g : Br.G D.nbr i w hw) :
    locOC C (chiRatO D.nd i c) g 0 0 = (((chiT C θ 1 g)⁻¹ * chiT C θ c g : (↥(OL C.LL))ˣ) : ↥(OL C.LL)) := by sorry
