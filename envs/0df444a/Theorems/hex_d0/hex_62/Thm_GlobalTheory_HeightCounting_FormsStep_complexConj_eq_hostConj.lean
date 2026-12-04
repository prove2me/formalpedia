-- Prove2me | Theorems.hex_d0.hex_62.Thm_GlobalTheory_HeightCounting_FormsStep_complexConj_eq_hostConj
-- name    : GlobalTheory.HeightCounting.FormsStep.complexConj_eq_hostConj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:47:26.419407+00:00
-- url     : https://prove2.me/theorems/d06291b0-3e12-5c13-840e-ae7186983ff3
-- title:
--   Forms Step: complex Conj eq host Conj
-- statement:
--   The Forms Step construction uses the complex Conj eq host Conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CmTypeEmbeddingAtSideDistinctNonconjugate.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CmTypeEmbeddingAtSideDistinctNonconjugate.lean#L8-L10

import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
import Definitions.hex_01.hex_9b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapSplit
import Definitions.hex_35.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmTypeEmbeddingAtSideDistinctNonconjugate
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep

theorem GlobalTheory.HeightCounting.FormsStep.complexConj_eq_hostConj (D : D7) (x : D.host.E) : IsCMField.complexConj D.host.E x = D.host.conj x := by sorry
