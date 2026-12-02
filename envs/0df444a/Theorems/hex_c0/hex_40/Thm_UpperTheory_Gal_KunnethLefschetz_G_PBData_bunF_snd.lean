-- Prove2me | Theorems.hex_c0.hex_40.Thm_UpperTheory_Gal_KunnethLefschetz_G_PBData_bunF_snd
-- name    : UpperTheory.Gal.KunnethLefschetz.G.PBData.bunF_snd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:45:18.313061+00:00
-- url     : https://prove2.me/theorems/c0408266-cb47-5d72-b1d2-cf34793f7b68
-- title:
--   PBData: bun F snd
-- statement:
--   The PBData construction uses the bun F snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/EtaleCharts/LineUnitBunF.lean#L393-L393
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/EtaleCharts/LineUnitBunF.lean#L393-L393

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

theorem UpperTheory.Gal.KunnethLefschetz.G.PBData.bunF_snd : P.bunF ≫ pullback.snd P.bunV (PGL.pr d) = P.bunP := by sorry
