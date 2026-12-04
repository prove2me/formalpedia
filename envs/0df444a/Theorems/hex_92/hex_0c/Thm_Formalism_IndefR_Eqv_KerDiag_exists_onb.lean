-- Prove2me | Theorems.hex_92.hex_0c.Thm_Formalism_IndefR_Eqv_KerDiag_exists_onb
-- name    : Formalism.IndefR.Eqv.KerDiag.exists_onb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:15:31.835355+00:00
-- url     : https://prove2.me/theorems/920c65fb-62c3-5f6c-b4a4-71e57f633202
-- title:
--   Ker Diag: exists onb
-- statement:
--   The Ker Diag construction uses the exists onb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/IsSelfDualCOfBase.lean#L88-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/IsSelfDualCOfBase.lean#L88-L130

import Definitions.hex_3a.hex_2c.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_VecDiagYOf
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_NatCastKPZero
import Definitions.hex_24.hex_37.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SelfDualLatticeIsSelfDual
import Definitions.hex_3f.hex_c4.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_IoExist
import Definitions.hex_e9.hex_8a.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_IsSelfDualCOfBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Datum
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.KerDiag
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.IndefR.Eqv.KerDiag.exists_onb {V : HSp D} {S : D.what₂.Tau → SPar} (M : Formalism.IndefR.Mult.DSModel V S) (τ : D.what₂.Tau) :
    ∃ (B : Matrix (Fin V.rank) (Fin V.rank) ℂ) (p : ℕ), IsONBasis (gramAt D V τ) (Formalism.IndefR.Links.cart M τ) B p := by sorry
