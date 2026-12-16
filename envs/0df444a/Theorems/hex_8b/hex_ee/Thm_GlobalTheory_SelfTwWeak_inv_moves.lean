-- Prove2me | Theorems.hex_8b.hex_ee.Thm_GlobalTheory_SelfTwWeak_inv_moves
-- name    : GlobalTheory.SelfTwWeak.inv_moves
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:33:02.512374+00:00
-- url     : https://prove2.me/theorems/8beed6d0-0925-5bf0-bfd0-5d61d4656678
-- title:
--   Self Tw Weak: inv moves
-- statement:
--   The Self Tw Weak construction uses the inv moves property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TraceEqZeroOffSubgroupOfSelfTwist.lean#L80-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TraceEqZeroOffSubgroupOfSelfTwist.lean#L80-L86

import Mathlib
import Definitions.hex_55.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CyclicStrongAtCusp
import Definitions.hex_da.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteOrderHeckeCharGalois
import Definitions.hex_6a.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormCharacterGaloisCofinite
import Definitions.hex_a9.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobDenseOffFinite
import Definitions.hex_4e.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TraceEqZeroOffSubgroupOfSelfTwist
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.GLq
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.GalCut GlobalTheory.RoadU GlobalTheory.AboveL
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.SelfTwWeak

theorem GlobalTheory.SelfTwWeak.inv_moves {Ω K M : Type} [Field Ω] [Field K] [Algebra K Ω] [Field M] [Algebra M Ω] (g : G K Ω)
    (hg : ∃ x : M, g (algebraMap M Ω x) ≠ algebraMap M Ω x) : ∃ x : M, g⁻¹ (algebraMap M Ω x) ≠ algebraMap M Ω x := by sorry
