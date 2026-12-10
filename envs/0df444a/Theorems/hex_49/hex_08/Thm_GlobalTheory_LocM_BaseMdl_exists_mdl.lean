-- Prove2me | Theorems.hex_49.hex_08.Thm_GlobalTheory_LocM_BaseMdl_exists_mdl
-- name    : GlobalTheory.LocM.BaseMdl.exists_mdl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T17:48:22.741146+00:00
-- url     : https://prove2.me/theorems/49084dad-a6a4-5eb7-96c9-ad237cebac6e
-- title:
--   Base Mdl: exists mdl
-- statement:
--   The Base Mdl construction uses the exists mdl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalSystemBasesNonempty.lean#L261-L338
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalSystemBasesNonempty.lean#L261-L338

import Mathlib
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_SqrtNegDiscMemCoeffField
import Definitions.hex_ae.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsOpenChartFramedPointTestRing
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_5a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LawsFieldsSeparately
import Definitions.hex_84.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompFin
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_07.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemBasesNonempty
import Theorems.hex_ca.hex_34.Thm_GlobalTheory_Ex_UnifModel_exists_mdl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.BaseMdl
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ}

theorem GlobalTheory.LocM.BaseMdl.exists_mdl (hp : p.Prime) (hW : (p : ℂ) ∈ W.nonunits) (Y : LocalSystem Xo p W) (i₀ i : Idx H p)
    (hd : i₀.l.Dvd i.l) (hle : i₀.c.F ≤ i.c.F) :
    ∃ Z : Mdl Y i₀, Z.i = i ∧ IsIso Z.π ∧ ∀ σ, Z.ty σ = ∅ := by sorry
