-- Prove2me | Theorems.hex_76.hex_7b.Thm_UpperTheory_V_Z_Sym_Dict_Br_suIff
-- name    : UpperTheory.V.Z.Sym.Dict.Br.suIff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:51:56.618258+00:00
-- url     : https://prove2.me/theorems/767b6c1e-13eb-5d9e-8873-64d26e31da75
-- title:
--   Br: su Iff
-- statement:
--   The Br construction uses the su Iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GeneralizedEigenspaces/GlobalRationalGL/IntegralConjugation/MemDxIff.lean#L35-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GeneralizedEigenspaces/GlobalRationalGL/IntegralConjugation/MemDxIff.lean#L35-L64

import Definitions.hex_30.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_GlobalRationalGL_EStar
import Definitions.hex_ce.hex_d6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_GlobalRationalGL_IntegralConjugation_MemDxIff
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.SplitWeil Formalism.BasicNotions Matrix
open UpperTheory.V UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Dict UpperTheory.V.Z.Sym.Dict.Br UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Glob
open UpperTheory.V.W (Plc Lp)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem UpperTheory.V.Z.Sym.Dict.Br.suIff :
    ∀ (K : Type) [Field K] (Δ : K), (∀ g : DX Δ, star (mt g) * mt g = (mt g).det • (1 : Matrix (Fin 2) (Fin 2) (Lsq K Δ)) ∧ star (mt g).det = (mt g).det) ∧ ∀ x : Matrix (Fin 2) (Fin 2) (Lsq K Δ), star x * x = 1 → x.det = 1 → ∃ g : DX Δ, mt g = x := by sorry
