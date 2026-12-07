-- Prove2me | Theorems.hex_d5.hex_cb.Thm_GlobalTheory_DblStabSkewCpt_isCompact_stab_dbl
-- name    : GlobalTheory.DblStabSkewCpt.isCompact_stab_dbl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:23:44.96627+00:00
-- url     : https://prove2.me/theorems/d5cbb158-bfda-5837-9779-92ccaf389b4b
-- title:
--   Dbl Stab Skew Cpt: is Compact stab dbl
-- statement:
--   The Dbl Stab Skew Cpt construction uses the is Compact stab dbl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCompactStabDbl.lean#L12-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCompactStabDbl.lean#L12-L23

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_0f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactOfIsStabSkew
import Definitions.hex_2a.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactStabDbl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling
open GlobalTheory GlobalTheory.DblStabSkewCpt

theorem GlobalTheory.DblStabSkewCpt.isCompact_stab_dbl : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n r s : ℕ) (W : Spc F E n),
    B.IsGood σ → W.IsSkew σ B r s →
    ∀ W₂ : Spc F E (n + n), W₂.J = dblGram finSumFinEquiv W.J → W₂.L = sumLat finSumFinEquiv W.L W.L →
    (∀ w, W₂.θ w = blkMat finSumFinEquiv (W.θ w) (-W.θ w)) →
    ∀ K : Subgroup (UA σ W₂.J), IsStab B K → IsCompact (K : Set (UA σ W₂.J)) := by sorry
