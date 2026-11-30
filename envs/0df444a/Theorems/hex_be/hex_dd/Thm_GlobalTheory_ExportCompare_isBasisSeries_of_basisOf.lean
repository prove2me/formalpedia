-- Prove2me | Theorems.hex_be.hex_dd.Thm_GlobalTheory_ExportCompare_isBasisSeries_of_basisOf
-- name    : GlobalTheory.ExportCompare.isBasisSeries_of_basisOf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:10:47.680139+00:00
-- url     : https://prove2.me/theorems/bedd17db-d6de-5133-9af4-f81c038f8c4f
-- title:
--   Export Compare: is Basis Series of basis Of
-- statement:
--   The Export Compare construction uses the is Basis Series of basis Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GoodPartMemBasisSeries.lean#L534-L553
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GoodPartMemBasisSeries.lean#L534-L553

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_c9.hex_89.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_ToricLatticeDenominators
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_0d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodPartMemBasisSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen
open scoped TensorProduct
open GlobalTheory GlobalTheory.ExportCompare
open GlobalTheory.IndefiniteRowSideFullHecke
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
  (Y : NExp D.R D.host D.what₂ D.LL0 N X) (i : X.Tw) (j : ℕ) (b : Bool)
variable (E : Formalism.MainNotions.IntegralHeckeForms.ExpDat Y)

theorem GlobalTheory.ExportCompare.isBasisSeries_of_basisOf (hE : E.Dat0 i j b = Set.univ) (S : Finset (Y.Dat i j b))
    (h1 : Formalism.MainNotions.IntegralHeckeForms.FullRk Y E i j b (Formalism.MainNotions.IntegralHeckeForms.SgJ Y E i j b))
    (h2 : Formalism.MainNotions.IntegralHeckeForms.BasisOf Y i j b (Formalism.MainNotions.IntegralHeckeForms.SgJ Y E i j b) S) :
    ToricLatticeDenominators.IsBasisSeries Y i j b (fun a : Fin S.card => (S.equivFin.symm a : Y.Dat i j b)) := by sorry
