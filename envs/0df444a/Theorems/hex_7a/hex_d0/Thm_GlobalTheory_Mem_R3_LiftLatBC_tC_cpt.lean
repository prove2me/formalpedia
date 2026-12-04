-- Prove2me | Theorems.hex_7a.hex_d0.Thm_GlobalTheory_Mem_R3_LiftLatBC_tC_cpt
-- name    : GlobalTheory.Mem.R3.LiftLatBC.tC_cpt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:48:29.608592+00:00
-- url     : https://prove2.me/theorems/7ad0b359-04ae-54f3-810c-2df5865063a4
-- title:
--   Lift Lat BC: t C cpt
-- statement:
--   The Lift Lat BC construction uses the t C cpt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlockBaseChangeAt.lean#L46-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlockBaseChangeAt.lean#L46-L51

import Mathlib
import Definitions.hex_0d.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockBaseChange
import Definitions.hex_92.hex_c5.Def_Formalism_LocalToGlobal_IndefiniteReal_PartsOrth
import Definitions.hex_34.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockBaseChangeAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.LiftLatBC
open Module NumberField Formalism.L2.DIV Formalism.DivisionValues
open scoped Matrix
variable {K K' : Type} [Field K] [NumberField K] [StarRing K] [Field K'] [NumberField K'] [StarRing K']
  {G G' : Type} [Group G] [Fintype G] [Group G'] [Fintype G'] {Pl0 Pl0' : Type}
open Formalism.IndefR.Cx Formalism.L2.Indef
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {A : DefAmb Bs} (X : CxData A)
  {fc : DefSub A → DefFace Bs}

theorem GlobalTheory.Mem.R3.LiftLatBC.tC_cpt (cr : Crd A fc) (b : Bool) (j : Bs.J) (t : Bs.Tup) (x : Fin ((lv (fc X.zs) b).dZ j t) → K) :
    X.tC cr b j t (cpt Bs.v0.embedding x) = X.θ' j t (X.jL j t (cr.toL X.zs b j t x)) := by sorry
