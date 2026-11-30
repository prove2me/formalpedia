-- Prove2me | Theorems.hex_5b.hex_20.Thm_P2M_UpperTheory_V_Z_Sym_Loc_quo_mul__bc25038e6832
-- name    : P2M_UpperTheory_V_Z_Sym_Loc_quo_mul__bc25038e6832
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:21:06.98644+00:00
-- url     : https://prove2.me/theorems/5b20f2b0-e2bb-5e05-8c10-081189040fa8
-- title:
--   P2 M Upper Theory V Z Sym Loc quo mul  bc25038e6832: P2 M Upper Theory V Z Sym Loc quo mul  bc25038e6832
-- statement:
--   The P2 M Upper Theory V Z Sym Loc quo mul  bc25038e6832 construction uses the P2 M Upper Theory V Z Sym Loc quo mul  bc25038e6832 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/CintIdx.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/CintIdx.lean#L10-L11

import Definitions.hex_1b.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_NormOneIsCoboundaryUnramifiedQuadratic
import Definitions.hex_c7.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_CintIdx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open QuadraticAlgebra
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {τ : K}

theorem P2M_UpperTheory_V_Z_Sym_Loc_quo_mul__bc25038e6832 (a b : (Etau K τ)ˣ) : quo (a * b) = quo a * quo b := by sorry

alias «UpperTheory».«V».«Z».«Sym».«Loc».«quo_mul'» := P2M_UpperTheory_V_Z_Sym_Loc_quo_mul__bc25038e6832
