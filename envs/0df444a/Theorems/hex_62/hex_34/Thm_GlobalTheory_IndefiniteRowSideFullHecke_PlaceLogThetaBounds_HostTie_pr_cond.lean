-- Prove2me | Theorems.hex_62.hex_34.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PlaceLogThetaBounds_HostTie_pr_cond
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds.HostTie.pr_cond
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:07:14.55727+00:00
-- url     : https://prove2.me/theorems/62341417-5fbf-5314-b6ae-459faa2746a9
-- title:
--   Host Tie: pr cond
-- statement:
--   The Host Tie construction uses the pr cond property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/TopPlaceLogTheta.lean#L147-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/TopPlaceLogTheta.lean#L147-L148

import Mathlib
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_e5.hex_52.Def_Formalism_LocalToGlobal_Divisibility_DivisionHeightBoundStatement
import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_d5.hex_72.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TopPlaceLogTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
open Formalism.LatticeIndexTer (ph)
variable {D : D7} (N : NumDatum) {X : Fields} (s : Seam D X) (Pr : Primes X)
variable {N s Pr}

theorem GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds.HostTie.pr_cond (h : HostTie N s Pr) : Pr.cond = D.host.condN := by sorry
