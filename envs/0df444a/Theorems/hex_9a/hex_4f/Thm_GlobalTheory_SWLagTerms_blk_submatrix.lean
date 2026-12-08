-- Prove2me | Theorems.hex_9a.hex_4f.Thm_GlobalTheory_SWLagTerms_blk_submatrix
-- name    : GlobalTheory.SWLagTerms.blk_submatrix
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T22:05:20.258723+00:00
-- url     : https://prove2.me/theorems/9a4f6915-68c5-5831-8512-4ce64567a944
-- title:
--   SWLag Terms: blk submatrix
-- statement:
--   The SWLag Terms construction uses the blk submatrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsRationalUnitaryDoubledLagrangianFrameWitt.lean#L204-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsRationalUnitaryDoubledLagrangianFrameWitt.lean#L204-L206

import Mathlib
import Definitions.hex_b3.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameOfFst
import Definitions.hex_25.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRationalUnitaryDoubledLagrangianFrameWitt
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open GlobalTheory.RawLift GlobalTheory.SWLagTerms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SWLagTerms
open Matrix Formalism.UG GlobalTheory.LagWitt
variable {D : D7}

theorem GlobalTheory.SWLagTerms.blk_submatrix (W : HSp D) (g : Matrix (Fin W.rank ⊕ Fin W.rank) (Fin W.rank ⊕ Fin W.rank) D.host.E) :
    blk W (g.submatrix finSumFinEquiv.symm finSumFinEquiv.symm) = g := by sorry
