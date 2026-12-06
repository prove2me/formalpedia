-- Prove2me | Theorems.hex_86.hex_df.Thm_P2M_DifferentiableLines_laU_add__3c114d832d47
-- name    : P2M_DifferentiableLines_laU_add__3c114d832d47
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:52:28.686545+00:00
-- url     : https://prove2.me/theorems/86df3ef9-c736-5000-9287-e0bc4c9fe2cc
-- title:
--   P2 M Differentiable Lines la U add  3c114d832d47: P2 M Differentiable Lines la U add  3c114d832d47
-- statement:
--   The P2 M Differentiable Lines la U add  3c114d832d47 construction uses the P2 M Differentiable Lines la U add  3c114d832d47 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ProjectiveValuations/ExistsChartFrBor.lean#L53-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ProjectiveValuations/ExistsChartFrBor.lean#L53-L62

import Mathlib
import Definitions.hex_c6.hex_ed.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsVanBdOfMemExtVanZ
import Definitions.hex_82.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecondCountableTopologyOfIsProjOver
import Definitions.hex_ef.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OffZero
import Definitions.hex_6b.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfS
import Definitions.hex_37.hex_43.Def_Development_WeilBound_CoreStatements_ProjectiveValuations_NV
import Definitions.hex_4e.hex_97.Def_Development_WeilBound_CoreStatements_ProjectiveValuations_ExistsChartFrBor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.CompanionTheory.Ar.OntoDef GlobalTheory.CompHS
open GlobalTheory.CompanionTheory.Ar.HolExt
noncomputable section
open DifferentiableLines
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {r : ℕ} {σ : c.F →+* ℂ}

theorem P2M_DifferentiableLines_laU_add__3c114d832d47 (V : Unf Xo c σ r) (a a' : (E →+* ℂ) × ℕ → ℕ) {n n' : ℕ} (hn : Even n) (hn' : Even n') (k : V.Comp) :
    laU V (a + a') (n + n') k = laU V a n k + laU V a' n' k := by sorry

alias «DifferentiableLines».«laU_add'» := P2M_DifferentiableLines_laU_add__3c114d832d47
