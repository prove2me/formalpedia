-- Prove2me | Theorems.hex_5f.hex_64.Thm_GlobalTheory_CompanionTheory_SphComp_form_heckeVec_dosetInd
-- name    : GlobalTheory.CompanionTheory.SphComp.form_heckeVec_dosetInd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:20:29.538116+00:00
-- url     : https://prove2.me/theorems/5f649d62-d251-566c-9db1-17f28721a241
-- title:
--   Sph Comp: form hecke Vec doset Ind
-- statement:
--   The Sph Comp construction uses the form hecke Vec doset Ind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormHeckeVecDosetInd.lean#L10-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormHeckeVecDosetInd.lean#L10-L51

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_f6.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormHeckeVecDosetInd
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphComp

theorem GlobalTheory.CompanionTheory.SphComp.form_heckeVec_dosetInd {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] {K : Subgroup G}
    (hK : IsCommensurated K) (ρ : Representation ℂ G V) {x : V} (hx : x ∈ fixed ρ K)
    (l : Module.Dual ℂ V) (hl : ∀ k ∈ K, l ∘ₗ ρ k = l) (g : G) :
    l (heckeVec ρ K (dosetInd ℂ K g) x) =
      (Nat.card {c : G ⧸ K // (c.out : G) ∈ DoubleCoset.doubleCoset g (K : Set G) K} : ℂ) * l (ρ g x) := by sorry
