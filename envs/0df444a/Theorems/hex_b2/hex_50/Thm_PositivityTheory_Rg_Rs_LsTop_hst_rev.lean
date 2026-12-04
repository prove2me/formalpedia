-- Prove2me | Theorems.hex_b2.hex_50.Thm_PositivityTheory_Rg_Rs_LsTop_hst_rev
-- name    : PositivityTheory.Rg.Rs.LsTop.hst_rev
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:05:59.142476+00:00
-- url     : https://prove2.me/theorems/b250f876-8813-57e3-910a-698dfd075103
-- title:
--   Ls Top: hst rev
-- statement:
--   The Ls Top construction uses the hst rev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/LocSubOf.lean#L52-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/LocSubOf.lean#L52-L64

import Definitions.hex_b8.hex_2a.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_LsProps
import Definitions.hex_87.hex_7b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_ResidualSpectrumHilbertSum_ResidualSpectrumTensors_PiTensorTwistTprod
import Definitions.hex_68.hex_44.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_LocSubOf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.PRep GlobalTheory.LocGL
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.LsTop
open PositivityTheory.RSHS.LS

theorem PositivityTheory.Rg.Rs.LsTop.hst_rev (a d : ℕ) (i : Fin d) :
    ((-spehExp d i + a * spehExp d i : ℝ) : ℂ) =
      ((modExp (fun _ : Fin d => Fin a) i : ℤ) : ℂ) / 2 + (((d : ℂ) - 1) / 2 - ((i.rev : ℕ) : ℂ)) := by sorry
