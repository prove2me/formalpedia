-- Prove2me | Theorems.hex_ac.hex_2a.Thm_UpperTheory_V_Z_Sym_Loc_fZK_conj
-- name    : UpperTheory.V.Z.Sym.Loc.fZK_conj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:24:01.749827+00:00
-- url     : https://prove2.me/theorems/ac2a8fcd-ac36-55c6-94c4-d18a9f47ba3f
-- title:
--   Loc: f ZK conj
-- statement:
--   The Loc construction uses the f ZK conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/ScalarComm.lean#L70-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/ScalarComm.lean#L70-L111

import Definitions.hex_ad.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_WTrans
import Definitions.hex_17.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_ExistsOfGOrbNe
import Definitions.hex_fa.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_ScalarComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
open QuadraticAlgebra UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] {Δ τ : K}

theorem UpperTheory.V.Z.Sym.Loc.fZK_conj (L : IsLoc O Δ) {χ : Kˣ →* ℂˣ} (hχ : Unr O χ) {u : GL (Fin 2) K} (hu : u ∈ ZK O K) (g : GL (Fin 2) K) :
    fZK O χ (u⁻¹ * g * u) = fZK O χ g := by sorry
