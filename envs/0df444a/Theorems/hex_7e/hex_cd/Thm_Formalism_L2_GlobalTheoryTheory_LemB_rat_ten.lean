-- Prove2me | Theorems.hex_7e.hex_cd.Thm_Formalism_L2_GlobalTheoryTheory_LemB_rat_ten
-- name    : Formalism.L2.GlobalTheoryTheory.LemB.rat_ten
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T06:10:14.871614+00:00
-- url     : https://prove2.me/theorems/7ecd727c-478b-5f20-9a94-11e4575f2384
-- title:
--   Lem B: rat ten
-- statement:
--   The Lem B construction uses the rat ten property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/CoordinateLengths/RatStab.lean#L126-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/CoordinateLengths/RatStab.lean#L126-L176

import Definitions.hex_70.hex_30.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_IntSpanLeRat
import Definitions.hex_15.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_BwAValIntegralNonneg
import Definitions.hex_17.hex_e0.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_WeylLengthDiagonalUnitUniformiser
import Definitions.hex_ed.hex_02.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SwRowGenMonomial
import Definitions.hex_ff.hex_28.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_RankConditionsOfLayerTwo
import Definitions.hex_71.hex_99.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_RatStab
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_Geo_Def_G1_IsFrame_map
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LemB
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms NumberField MvPolynomial Formalism.L2.GlobalTheoryTheory.LocalLatticeBases

theorem Formalism.L2.GlobalTheoryTheory.LemB.rat_ten (D : D7) {N : ℕ} (lam : D.what₂.Tau → DomWeight N) (s : Finset D.what₂.Tau) :
    ∀ (g : D.what₂.Tau → MvPolynomial (Fin N × Fin N) ℂ),
      (∀ τ ∈ s, g τ ∈ bwA_span (ratO D) le_rfl (lam τ).natW) →
      (∀ τ ∉ s, ∃ f ∈ delSq ℤ N (lam τ), g τ = MvPolynomial.map (Int.castRingHom ℂ) f) →
      ∀ r : D.what₂.LL, D.what₂.embLL r • Formalism.L2.Forms.ten g ∈ RatSpan D lam := by sorry
