-- Prove2me | Theorems.hex_74.hex_fd.Thm_UpperTheory_FiniteGenerationAndTorsion_fgShift
-- name    : UpperTheory.FiniteGenerationAndTorsion.fgShift
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:00:19.505114+00:00
-- url     : https://prove2.me/theorems/74fdfcd9-6c2e-50c6-814c-30d8ebae607a
-- title:
--   Finite Generation And Torsion: fg Shift
-- statement:
--   The Finite Generation And Torsion construction uses the fg Shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/FinitelyGeneratedTorsion/FgShift.lean#L78-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/FinitelyGeneratedTorsion/FgShift.lean#L78-L80

import Definitions.hex_8f.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_FinitelyGeneratedTorsion_TensTorsion
import Definitions.hex_0f.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_QuotientsEquivOfKerEq
import Definitions.hex_1e.hex_c2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_GroupHomologyLongExact
import Definitions.hex_a8.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_ImageRep
import Definitions.hex_fa.hex_ea.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_PermCard
import Definitions.hex_aa.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_FinitelyGeneratedTorsion_FgShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory
open UpperTheory UpperTheory.FiniteGenerationAndTorsion
open UpperTheory.V.KH

theorem UpperTheory.FiniteGenerationAndTorsion.fgShift : FgShift := by sorry
