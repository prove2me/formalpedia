-- Prove2me | Theorems.hex_ad.hex_88.Thm_GlobalTheory_SeenSize_vFin_mulVec_le
-- name    : GlobalTheory.SeenSize.vFin_mulVec_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:18:37.422791+00:00
-- url     : https://prove2.me/theorems/ad88bcb2-bff9-539f-90d7-56634ee03f8b
-- title:
--   Seen Size: v Fin mul Vec le
-- statement:
--   The Seen Size construction uses the v Fin mul Vec le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LeAdelicVectorSizeProductMulUnitaryQuotientHeigh.lean#L52-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LeAdelicVectorSizeProductMulUnitaryQuotientHeigh.lean#L52-L64

import Mathlib
import Definitions.hex_6d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VsizeNonneg
import Definitions.hex_b2.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FinitePlaceRelativeNormLeLocalSizePowStatement
import Definitions.hex_5e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfinitePlaceRelativeNormLeMaxEmbeddingPowStatement
import Definitions.hex_a0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeAdelicVectorSizeProductMulUnitaryQuotientHeigh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.AdelicU GlobalTheory.HtOrth
open scoped NNReal TensorProduct
open GlobalTheory GlobalTheory.SeenSize
variable {D : D7}

theorem GlobalTheory.SeenSize.vFin_mulVec_le (V : HSp D) (g : GA D V) (v : HeightOneSpectrum (𝓞 D.host.F)) (x : Fin V.rank → AE D) :
    vFin v (Formalism.L2.Theta.mt V g *ᵥ x) ≤
      htFin D.host.F v (Formalism.UG.bc (compFin D.host.F D.host.E v) (matHom V g)) * vFin v x := by sorry
