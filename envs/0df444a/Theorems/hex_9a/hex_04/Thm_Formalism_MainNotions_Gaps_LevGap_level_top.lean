-- Prove2me | Theorems.hex_9a.hex_04.Thm_Formalism_MainNotions_Gaps_LevGap_level_top
-- name    : Formalism.MainNotions.Gaps.LevGap.level_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:01:56.930003+00:00
-- url     : https://prove2.me/theorems/9a044bd2-4e7b-5f03-a3e3-f7143a1986a8
-- title:
--   Lev Gap: level top
-- statement:
--   The Lev Gap construction uses the level top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapTop.lean#L457-L537
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapTop.lean#L457-L537

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_ed.hex_8e.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabfin
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_6f.hex_b3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LevGap
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
attribute [local instance] Algebra.TensorProduct.rightAlgebra
attribute [local instance] Formalism.MainNotions.Gaps.LevGap.topT'

theorem Formalism.MainNotions.Gaps.LevGap.level_top (σ : E →ₐ[F] E) (J : Matrix n n E) (Λ : Submodule (𝓞 E) (n → E))
    (N N' c : ℕ) (hN : N ≠ 0) (hN' : N' ≠ 0) (hc : c ≠ 0)
    (h1 : ∀ j, (N : E) • (Pi.single j 1 : n → E) ∈ Λ)
    (h2 : ∀ x ∈ Λ, ∀ i, (N' : E) * x i ∈ intOE E)
    (Uloc : ∀ v : HeightOneSpectrum (𝓞 F), Subgroup (GL n (E ⊗[F] v.adicCompletion F)))
    (hlev : ∀ v, Uloc v ≤ levelVL σ J v Λ)
    (hcong : ∀ v : HeightOneSpectrum (𝓞 F), ∀ g ∈ UPts σ J (v.adicCompletion F), CongAt v c g → CongAt v c g⁻¹ → g ∈ Uloc v)
    (U : Subgroup (GL n (E ⊗[F] 𝔸)))
    (hU : ∀ x, x ∈ U ↔ x ∈ UPts σ J 𝔸 ∧ ∀ v, bc (prV (E := E) v) x ∈ Uloc v) :
    IsCompact (U : Set (GL n (E ⊗[F] 𝔸))) ∧ IsOpen {x : UPts σ J 𝔸 | (x : GL n (E ⊗[F] 𝔸)) ∈ U} := by sorry
