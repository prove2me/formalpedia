-- Prove2me | Theorems.hex_91.hex_43.Thm_Formalism_L2_Col_levPack_frLat
-- name    : Formalism.L2.Col.levPack_frLat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T09:34:37.511482+00:00
-- url     : https://prove2.me/theorems/9143972f-629f-58f0-9be8-9fe9c435c777
-- title:
--   Col: lev Pack fr Lat
-- statement:
--   The Col construction uses the lev Pack fr Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/LevPackFrLat.lean#L52-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/LevPackFrLat.lean#L52-L64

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

theorem Formalism.L2.Col.levPack_frLat (S : GSplit (Pr := Pr) hc) (H : HCrd Pr n fun c => (s c).1.L) (i : Fin 2) (v : HeightOneSpectrum (𝓞 X.F))
    (h : (Pr.g i : 𝓞 X.F) ∈ v.asIdeal) (t : Fin H.n' → v.adicCompletion X.F) :
    (∃ x ∈ Formalism.L2.Herm.locL v (levPack hc hX hPr σ₀ u Λ c₀ s hS hs hK H).lev.Lb, ∀ b, (S.sp i v h (x b)).1 = t b) ↔
      ∀ b, (((1 : GL (Fin H.n') (v.adicCompletion X.F))⁻¹ : GL (Fin H.n') (v.adicCompletion X.F)) :
        Matrix (Fin H.n') (Fin H.n') (v.adicCompletion X.F)).mulVec t b ∈ v.adicCompletionIntegers X.F := by sorry
