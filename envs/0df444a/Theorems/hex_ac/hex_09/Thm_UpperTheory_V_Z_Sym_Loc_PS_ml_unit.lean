-- Prove2me | Theorems.hex_ac.hex_09.Thm_UpperTheory_V_Z_Sym_Loc_PS_ml_unit
-- name    : UpperTheory.V.Z.Sym.Loc.PS.ml_unit
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:22:03.842363+00:00
-- url     : https://prove2.me/theorems/ac092cdf-cc91-5937-9fac-89fa41cc45ee
-- title:
--   PS: ml unit
-- statement:
--   The PS construction uses the ml unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/IrreducibleParity/MemCOfInt.lean#L166-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/IrreducibleParity/MemCOfInt.lean#L166-L174

import Definitions.hex_4c.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_Fv
import Definitions.hex_ab.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_LatCls
import Definitions.hex_d2.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_MemCOfInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.PS
open QuadraticAlgebra
variable {O : Type} [CommRing O] {K : Type} [Field K] [Algebra O K] {τ : K}

theorem UpperTheory.V.Z.Sym.Loc.PS.ml_unit {S : Set (Etau K τ)} (h : ∃ s : Finset (Etau K τ), S = Submodule.span O (s : Set (Etau K τ)))
    (ε : Oˣ) (s : Kˣ) (hs : algebraMap O K ε = s) : ml (sc τ s) S = S := by sorry
