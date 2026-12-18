-- Prove2me | Theorems.hex_74.hex_37.Thm_GlobalTheory_CovHt_Link_DenseBound_strHom_finiteType
-- name    : GlobalTheory.CovHt.Link.DenseBound.strHom_finiteType
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-17T23:18:23.464862+00:00
-- url     : https://prove2.me/theorems/7437da1a-dae4-5518-93fe-09f95683afb1
-- title:
--   Dense Bound: str Hom finite Type
-- statement:
--   The Dense Bound construction uses the str Hom finite Type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivativeBoundAllPoints.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivativeBoundAllPoints.lean#L19-L26

import Mathlib
import Definitions.hex_51.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DrAtNonneg
import Definitions.hex_84.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExtPointSpecializingOutsideBasicOpen
import Definitions.hex_89.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicApproxAlgebraicPointStatement
import Definitions.hex_48.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicPointAffineApproxStatement
import Definitions.hex_af.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivativeBoundAllPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
open AlgebraicGeometry CategoryTheory
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.CovHt.Link.DenseBound

theorem GlobalTheory.CovHt.Link.DenseBound.strHom_finiteType {F : Type} [Field F] (Y : Var F) (U : Y.X.Opens) (hU : IsAffineOpen U) :
    (HorizPt.strHom Y.str U).hom.FiniteType := by sorry
