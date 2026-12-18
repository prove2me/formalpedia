-- Prove2me | Theorems.hex_4d.hex_45.Thm_GlobalTheory_ChainPts_SysB_HT_exists_extend
-- name    : GlobalTheory.ChainPts.SysB.HT.exists_extend
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T01:09:05.042486+00:00
-- url     : https://prove2.me/theorems/4d45274f-12b1-5548-8262-9f435876d27e
-- title:
--   HT: exists extend
-- statement:
--   The HT construction uses the exists extend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCombInt.lean#L21-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCombInt.lean#L21-L30

import Mathlib
import Definitions.hex_db.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActMatApply
import Definitions.hex_53.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaRingStatement
import Definitions.hex_85.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorsionCharEqOfEqOnTorsion
import Definitions.hex_6b.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorsionCharExtendsDivisibleLevel
import Definitions.hex_e7.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitOfPowEqOne
import Definitions.hex_fd.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCombInt
import Theorems.hex_35.hex_a6.Thm_GlobalTheory_AbLaw_CechOne_exists_extend
import Theorems.hex_cf.hex_18.Thm_GlobalTheory_ArcPoint_exists_extend
import Theorems.hex_59.hex_4b.Thm_GlobalTheory_Ex_ExtModel_exists_extend
import Theorems.hex_c8.hex_96.Thm_GlobalTheory_FamAut_exists_extend
import Theorems.hex_c4.hex_82.Thm_GlobalTheory_FamIntAt_exists_extend
import Theorems.hex_a9.hex_b1.Thm_GlobalTheory_LN_GenericPoint_exists_extend
import Theorems.hex_57.hex_af.Thm_GlobalTheory_ModelFacts_exists_extend
import Theorems.hex_c3.hex_1d.Thm_GlobalTheory_PeriodChart_exists_extend
import Theorems.hex_67.hex_27.Thm_GlobalTheory_PtNorm_exists_extend
import Theorems.hex_d5.hex_55.Thm_GlobalTheory_QuasiAffineTorus_exists_extend
import Theorems.hex_9d.hex_9a.Thm_GlobalTheory_TorsFrameInt_exists_extend
import Theorems.hex_23.hex_b6.Thm_GlobalTheory_TorsionGenerators_exists_extend
import Theorems.hex_a8.hex_72.Thm_GlobalTheory_UnramTorsion_exists_extend
import Theorems.hex_a1.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_extend

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry NumberField MonObj WithConv
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.GroupBplus GlobalTheory.LineNorm
open Formalism.MainNotions.DIV.Cons (intO SCF)
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.SysB GlobalTheory.ChainPts.SysB.HT

theorem GlobalTheory.ChainPts.SysB.HT.exists_extend {G G' K : Type} [CommGroup G] [CommGroup G'] [Field K] [IsAlgClosed K] (j : G →* G')
    (hj : Function.Injective j) (f : G →* Kˣ) : ∃ f' : G' →* Kˣ, ∀ g, f' (j g) = f g := by sorry
