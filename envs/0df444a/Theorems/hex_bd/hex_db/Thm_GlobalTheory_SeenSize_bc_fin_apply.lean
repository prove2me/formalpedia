-- Prove2me | Theorems.hex_bd.hex_db.Thm_GlobalTheory_SeenSize_bc_fin_apply
-- name    : GlobalTheory.SeenSize.bc_fin_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:18:31.861576+00:00
-- url     : https://prove2.me/theorems/bddb2777-f7dc-53c9-9cd8-0afed71bda3b
-- title:
--   Seen Size: bc fin apply
-- statement:
--   The Seen Size construction uses the bc fin apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LeAdelicVectorSizeProductMulUnitaryQuotientHeigh.lean#L35-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LeAdelicVectorSizeProductMulUnitaryQuotientHeigh.lean#L35-L36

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

theorem GlobalTheory.SeenSize.bc_fin_apply (V : HSp D) (g : GA D V) (v : HeightOneSpectrum (𝓞 D.host.F)) (i j : Fin V.rank) :
    (Formalism.UG.bc (compFin D.host.F D.host.E v) (matHom V g)).val i j = compFin D.host.F D.host.E v (Formalism.L2.Theta.mt V g i j) := by sorry
