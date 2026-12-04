-- Prove2me | Theorems.hex_b1.hex_38.Thm_GlobalTheory_Pst_vecCoord_mulVec
-- name    : GlobalTheory.Pst.vecCoord_mulVec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T05:33:52.446927+00:00
-- url     : https://prove2.me/theorems/b13804a0-753e-52ce-8635-95ebc692d0d5
-- title:
--   Pst: vec Coord mul Vec
-- statement:
--   The Pst construction uses the vec Coord mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteDimensionalFilDR.lean#L104-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteDimensionalFilDR.lean#L104-L109

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_de.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemFiniteCocyclesIffBcrisTensorCoboundary
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.CoeffExt
open Formalism.MainNotions.N (mapRep iotaOQ LocTie)
open GlobalTheory GlobalTheory.Pst
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
variable {LL' : Type} [Field LL'] [Algebra Qp LL'] [Algebra LL LL'] [IsScalarTower Qp LL LL']
  [FiniteDimensional LL LL'] {m : ℕ}
omit [Algebra Qp LL'] [IsScalarTower Qp LL LL']

theorem GlobalTheory.Pst.vecCoord_mulVec (M : Matrix (Fin m) (Fin m) LL) (x : Fin m → LL') (i : Fin (finrank LL LL')) :
    vecCoord LL LL' m ((M.map (algebraMap LL LL')).mulVec x) i = M.mulVec (vecCoord LL LL' m x i) := by sorry
