-- Prove2me | Theorems.hex_b7.hex_0b.Thm_P2M_UpperTheory_Gal_KunnethLefschetz_G_PBData__map_aug_20a1c61a1ddb
-- name    : P2M_UpperTheory_Gal_KunnethLefschetz_G_PBData__map_aug_20a1c61a1ddb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T10:45:18.952402+00:00
-- url     : https://prove2.me/theorems/b70ba037-5ed9-581d-9228-5da0631dcf18
-- title:
--   P2 M Upper Theory Gal Kunneth Lefschetz G PBData  map aug 20a1c61a1ddb: P2 M Upper Theory Gal Kunneth Lefschetz G PBData  map aug 20a1c61a1ddb
-- statement:
--   The P2 M Upper Theory Gal Kunneth Lefschetz G PBData  map aug 20a1c61a1ddb construction uses the P2 M Upper Theory Gal Kunneth Lefschetz G PBData  map aug 20a1c61a1ddb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/EtaleCharts/LineUnitBunF.lean#L395-L397
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/EtaleCharts/LineUnitBunF.lean#L395-L397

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
open UpperTheory.Gal.KunnethLefschetz.G.PBData
variable {T W : Scheme.{0}} {r : T ⟶ W} {d : ℕ} (P : PBData r d)

theorem P2M_UpperTheory_Gal_KunnethLefschetz_G_PBData__map_aug_20a1c61a1ddb : P.ρmap ≫ cechAug P.c = cechAug P.e ≫ sch.map r := by sorry

alias «UpperTheory».«Gal».«KunnethLefschetz».«G».«PBData».«ρmap_aug» := P2M_UpperTheory_Gal_KunnethLefschetz_G_PBData__map_aug_20a1c61a1ddb
