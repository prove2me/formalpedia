-- Prove2me | Theorems.hex_51.hex_b4.Thm_Formalism_MainNotions_GlobalTheoryTheory_tuGe_of
-- name    : Formalism.MainNotions.GlobalTheoryTheory.tuGe_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:16:45.457628+00:00
-- url     : https://prove2.me/theorems/51b4e9ec-9981-5727-a18b-ad6f667412c7
-- title:
--   Global Theory Theory: tu Ge of
-- statement:
--   The Global Theory Theory construction uses the tu Ge of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsL.lean#L322-L347
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsL.lean#L322-L347

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions

theorem Formalism.MainNotions.GlobalTheoryTheory.tuGe_of (D : D7) (L : SizeData₂ D) (C0 C Δ : ℝ) (w : ℕ → D.what₂.Tau → ℝ)
    (h5c : StandardLattice.TorusPairsWithVariant D L.sc C0 C) (hB : StandardLattice.DataB D L.sc C0 Δ w)
    (hDu : StandardLattice.FactDuStar D) (hDs : StandardLattice.FactDstar D)
    (hΓ : ∀ u, Real.log (D.mem u).A.GamP / ((D.R.f : ℝ) * D.R.k) ≤ 1)
    (hm : max C 0 * (L.sc.L + 1) + 2 ≤ 31 / 2 * D.R.m * L.sc.L) : L.TuGe := by sorry
