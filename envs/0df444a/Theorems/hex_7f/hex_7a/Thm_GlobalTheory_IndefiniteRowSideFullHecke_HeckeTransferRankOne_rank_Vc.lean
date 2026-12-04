-- Prove2me | Theorems.hex_7f.hex_7a.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HeckeTransferRankOne_rank_Vc
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.HeckeTransferRankOne.rank_Vc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T15:22:11.979078+00:00
-- url     : https://prove2.me/theorems/7f7a0b3a-947c-57be-a98f-7073a9ba1d46
-- title:
--   Hecke Transfer Rank One: rank Vc
-- statement:
--   The Hecke Transfer Rank One construction uses the rank Vc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/HeckeTransferRankOne.lean#L78-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/HeckeTransferRankOne.lean#L78-L79

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_2b.hex_f4.Def_Formalism_LocalToGlobal_ProjectiveLattices_KsHecke
import Definitions.hex_1f.hex_f3.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HeckeTransferRankOne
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
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.HeckeTransferRankOne
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT
  Formalism.L2.Pj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.IndefiniteRowSideFullHecke.HeckeTransferRankOne.rank_Vc (i : Fin D.R.m) : (Vc D i).rank = D.R.nV ∧ D.R.nV = D.R.r + D.R.t := by sorry
