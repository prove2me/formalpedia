-- Prove2me | Theorems.hex_ce.hex_fa.Thm_Formalism_L2_Col_levPack_fM_pi
-- name    : Formalism.L2.Col.levPack_fM_pi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T09:34:37.609617+00:00
-- url     : https://prove2.me/theorems/cefa39e0-2f8d-5e01-b99e-7d8f9533fb10
-- title:
--   Col: lev Pack f M pi
-- statement:
--   The Col construction uses the lev Pack f M pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/LevPackFrLat.lean#L44-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/LevPackFrLat.lean#L44-L50

import Definitions.hex_89.hex_ba.Def_Formalism_LocalToGlobal_Columns_JointLevelFrameZero
import Definitions.hex_58.hex_a8.Def_Formalism_LocalToGlobal_Columns_RecLevelLocF
import Definitions.hex_95.hex_93.Def_Formalism_LocalToGlobal_Columns_LevPackFrLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {X : Fields} {Pr : Primes X} (hc : CMData X.F X.E) (hX : X.Ok) (hPr : Pr.Ok) (σ₀ : X.K →+* ℂ) (u : Pr.Word)
  {n : ℕ} [NeZero n] (Λ : LevFam X.E X.K n Pr.vGs)
  (c₀ : DiaG X.E (Pr.vT u)) (s : DecoCl n (Pr.vT u) Pr.vGs Λ.grp → DecoSet X.E n (Pr.vT u) Pr.vGs)
  (hS : DecoPtSurj hc n (Pr.vT u) Pr.vGs) (hs : ∀ c, decoCls n (Pr.vT u) Pr.vGs Λ.grp (s c) = c) (hK : LocalLevelIsKOneAtT hc u Λ)

theorem Formalism.L2.Col.levPack_fM_pi (H : HCrd Pr n fun c => (s c).1.L) (v : HeightOneSpectrum (𝓞 X.F)) (hv : (Pr.T u : 𝓞 X.F) ∈ v.asIdeal)
    (a : intV X.E v) (ha : (a : X.E ⊗[X.F] v.adicCompletion X.F) = inclE (F := X.F) (v.adicCompletion X.F) (Pr.piT u : X.E))
    (m : (levPack hc hX hPr σ₀ u Λ c₀ s hS hs hK H).lev.fM v hv) : a • m = 0 := by sorry
