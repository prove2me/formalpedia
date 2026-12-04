-- Prove2me | Theorems.hex_8c.hex_cd.Thm_Formalism_IndefR_CxPass_BlockMetrics_quotMetC_through
-- name    : Formalism.IndefR.CxPass.BlockMetrics.quotMetC_through
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:41:27.971887+00:00
-- url     : https://prove2.me/theorems/8ccd587c-8dd2-54eb-87f9-0a237b02fb63
-- title:
--   Block Metrics: quot Met C through
-- statement:
--   The Block Metrics construction uses the quot Met C through property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassMet.lean#L90-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassMet.lean#L90-L148

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_50.hex_4e.Def_Formalism_BranchSandwichDivisors_StatementL
import Definitions.hex_ae.hex_e3.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassMet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass Formalism.IndefR.CxPass.BlockMetrics
open Formalism.L2.DIV

theorem Formalism.IndefR.CxPass.BlockMetrics.quotMetC_through {n m d d' : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosDef)
    (P : Matrix (Fin d) (Fin n) ℂ) (hP : Function.Surjective P.mulVec)
    (C : Matrix (Fin n) (Fin m) ℂ) (D : Matrix (Fin m) (Fin n) ℂ) (hDC : D * C = 1)
    (hE : (C * D)ᴴ * A = A * (C * D))
    (N : Matrix (Fin d) (Fin d) ℂ) (hN : P * (C * D) = N * P)
    (P' : Matrix (Fin d') (Fin m) ℂ) (hP' : Function.Surjective P'.mulVec)
    (J : Matrix (Fin d) (Fin d') ℂ) (hJ : Function.Injective J.mulVec)
    (hPC : P * C = J * P') :
    quotMetC P' (Cᴴ * A * C) = Jᴴ * quotMetC P A * J := by sorry
