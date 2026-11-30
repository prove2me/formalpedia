-- Prove2me | Theorems.hex_68.hex_6a.Thm_P2M_Formalism_MainNotions_N_K_Norm_IsConjM_congr__f0754f6399d0
-- name    : P2M_Formalism_MainNotions_N_K_Norm_IsConjM_congr__f0754f6399d0
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:12:07.158556+00:00
-- url     : https://prove2.me/theorems/686afd2e-3402-4536-9ba1-040e49eb1265
-- title:
--   P2 M Formalism Main Notions N K Norm Is Conj M congr  f0754f6399d0: P2 M Formalism Main Notions N K Norm Is Conj M congr  f0754f6399d0
-- statement:
--   The P2 M Formalism Main Notions N K Norm Is Conj M congr  f0754f6399d0 construction uses the P2 M Formalism Main Notions N K Norm Is Conj M congr  f0754f6399d0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/GlobalIndexTheoremPlacesOfRNAdm.lean#L285-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/GlobalIndexTheoremPlacesOfRNAdm.lean#L285-L289

import Definitions.hex_b7.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingDataOfIdempotents
import Definitions.hex_ed.hex_8f.Def_Formalism_AdmissibleDesigns_InvariantsEqBotIff
import Definitions.hex_58.hex_41.Def_Formalism_AdmissibleDesigns_GlobalIndexTheoremPlacesOfRNAdm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.Norm
variable {D : D7} (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
open Classical

theorem P2M_Formalism_MainNotions_N_K_Norm_IsConjM_congr__f0754f6399d0 {Γ K : Type} [CommRing K] {n : Type} [Fintype n] [DecidableEq n]
    {M₁ M₂ N₁ N₂ : Γ → Matrix n n K} (h : IsConjM M₁ M₂) (e1 : ∀ g, M₁ g = N₁ g) (e2 : ∀ g, M₂ g = N₂ g) :
    IsConjM N₁ N₂ := by sorry

alias «Formalism».«MainNotions».«N».«K».«Norm».«IsConjM».«congr'» := P2M_Formalism_MainNotions_N_K_Norm_IsConjM_congr__f0754f6399d0
