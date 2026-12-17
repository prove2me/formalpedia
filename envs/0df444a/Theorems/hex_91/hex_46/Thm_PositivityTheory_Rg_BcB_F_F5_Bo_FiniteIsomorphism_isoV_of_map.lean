-- Prove2me | Theorems.hex_91.hex_46.Thm_PositivityTheory_Rg_BcB_F_F5_Bo_FiniteIsomorphism_isoV_of_map
-- name    : PositivityTheory.Rg.BcB.F.F5.Bo.FiniteIsomorphism.isoV_of_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:11:14.970806+00:00
-- url     : https://prove2.me/theorems/91469f6a-41c2-54b2-8906-419c350de5cd
-- title:
--   Finite Isomorphism: iso V of map
-- statement:
--   The Finite Isomorphism construction uses the iso V of map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/FiniteDiscreteFamilies/LocalCompatibilityGL/FinIso.lean#L28-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/FiniteDiscreteFamilies/LocalCompatibilityGL/FinIso.lean#L28-L63

import Definitions.hex_32.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_FiniteDiscreteFamilies_LocalCompatibilityGL_FinDiscNOf
import Definitions.hex_8e.hex_d4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_ContinuousAdmissibleReps_AdmissibleDiscreteSpaces
import Definitions.hex_97.hex_e7.Def_Development_WeilBound_RepresentationTheoryGL_ConstantTermFiniteness_LieInvariants_InvariantOfLieOneLEqZero
import Definitions.hex_1c.hex_82.Def_PositivityTheory_AutomorphicForms_PublishedInputs_BorelInjectivity_EquivariantProjections_ExistsEquivariantProjOfLeSumIrreducible
import Definitions.hex_16.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_FiniteDiscreteFamilies_LocalCompatibilityGL_FinIso
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.F5.Bo PositivityTheory.Rg.BcB.F.F5.Bo.FiniteIsomorphism
open PositivityTheory.Rg.BcB.SpectralAccumulation.AdmDiscPf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}

theorem PositivityTheory.Rg.BcB.F.F5.Bo.FiniteIsomorphism.isoV_of_map {V V' : Submodule ℂ (Sm E N)} (hV : IsDiscrete V) (hV' : IsDiscrete V')
    (f : Sm E N →ₗ[ℂ] Sm E N) (hf : ∀ o, ∀ x ∈ V, f (act o x) = act o (f x)) (hfV : ∀ x ∈ V, f x ∈ V')
    (hne : ∃ x ∈ V, f x ≠ 0) : SpectralAccumulation.IsoV V V' := by sorry
