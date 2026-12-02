-- Prove2me | Theorems.hex_d3.hex_2c.Thm_UpperTheory_Gal_KunnethLefschetz_G_pts_inj
-- name    : UpperTheory.Gal.KunnethLefschetz.G.pts_inj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T10:45:17.665455+00:00
-- url     : https://prove2.me/theorems/d32ca379-2a97-5873-8525-6f4c5e6895ed
-- title:
--   G: pts inj
-- statement:
--   The G construction uses the pts inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/EtaleCharts/LineUnitBunF.lean#L76-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/EtaleCharts/LineUnitBunF.lean#L76-L85

import Definitions.hex_76.hex_b3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PBData
import Definitions.hex_6a.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompOfCechPt
import Definitions.hex_93.hex_a6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_LineUnitBunF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CrystallineSemistableComparison CrystallineSemistableComparison.Onto Simplicial
open UpperTheory UpperTheory.Gal UpperTheory.Gal.KunnethLefschetz UpperTheory.Gal.KunnethLefschetz.G
variable {Y X : Scheme.{0}} (f : Y ⟶ X)

theorem UpperTheory.Gal.KunnethLefschetz.G.pts_inj {k : ℕ} {U : Scheme.{0}} {z z' : Sx (cech f) k U} (e : pts f z = pts f z') : z = z' := by sorry
