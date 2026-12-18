-- Prove2me | Theorems.hex_ab.hex_b9.Thm_GlobalTheory_ShFam_Pad_AdmExist_exists_adm
-- name    : GlobalTheory.ShFam.Pad.AdmExist.exists_adm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T06:31:10.420417+00:00
-- url     : https://prove2.me/theorems/abb9f004-2476-5988-962e-8a4c713852a0
-- title:
--   Adm Exist: exists adm
-- statement:
--   The Adm Exist construction uses the exists adm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdmissibleModelsOfHtBound.lean#L107-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdmissibleModelsOfHtBound.lean#L107-L149

import Mathlib
import Definitions.hex_40.hex_b3.Def_Development_AbelianVarietyTheory_Statements_HeightBoundStatement_HTBoundSt
import Definitions.hex_77.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LineModel
import Definitions.hex_c2.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemModelMapStatement
import Definitions.hex_9d.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemCommonRefinementStatement
import Definitions.hex_b4.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemModelExistsStatement
import Definitions.hex_5a.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemLevelGrowthStatement
import Definitions.hex_38.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleModelsOfHtBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.TrueGeo GlobalTheory.Cartier
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open GlobalTheory.ShFam.Pad.AdmExist
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}

theorem GlobalTheory.ShFam.Pad.AdmExist.exists_adm [IsGalois ℚ E] (hB : HTBoundSt) {Dw : Datum H} (hr : 1 ≤ Dw.p + Dw.q) {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ}
    {W : ValuationSubring ℂ} (Y : LocalSystem Xo p W) (i₀ : Idx H p) (hp : p.Prime) (hW : (p : ℂ) ∈ W.nonunits)
    (hY : N2 Y ∧ ∀ i, (Y i).SplitFibres ∧ (Y i).N3 ∧ (Y i).N4) (n : ℕ) (hn : 1 + 1 / ((p : ℝ) - 1) < n) :
    ∃ z : admitted Y i₀, z.n = n := by sorry
