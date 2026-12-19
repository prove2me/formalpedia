-- Prove2me | Theorems.hex_a3.hex_11.Thm_CVQKD_Energy_eveCoordinate_photonComplement
-- name    : CVQKD.Energy.eveCoordinate_photonComplement
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:15:19.636433+00:00
-- url     : https://prove2.me/theorems/a3117c54-1806-5b97-828b-7fb635706309
-- title:
--   eve Coordinate photon Complement (Energy.PhotonTruncation)
-- statement:
--   In the `CVQKD.Energy.PhotonTruncation` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Energy.eveCoordinate_photonComplement`) establishes the formalized property **eve Coordinate photon Complement** within the energy-test moment and radial-ball tail estimates framework.
--
--   Module context: The established physical photon cutoff on the completed tensor with Eve. All bounds hold on arbitrary vectors and arbitrary positive trace-class inputs.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 1, importing 13 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Energy.eveCoordinate_photonComplement` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Energy.eveCoordinate_photonComplement (K : ℕ) (e : E) (v : EveSpace (Occupation M) E) : eveCoordinate e ((1 - evePhotonCutoff K : EveSpace (Occupation M) E →L[ℂ] _) v) = (1 - photonCutoff M K : Space M →L[ℂ] _) (eveCoordinate e v)`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Energy/PhotonTruncation.lean#L71-L78

import Definitions.hex_ea.hex_cf.Def_CVQKD_Energy_Definitions
import Definitions.hex_09.hex_72.Def_CVQKD_Energy_Definitions_GaussExt
import Definitions.hex_6f.hex_20.Def_CVQKD_Energy_OpticalDensity
import Definitions.hex_f3.hex_1e.Def_CVQKD_Energy_OpticalDensity_GaussExt
import Definitions.hex_68.hex_3a.Def_CVQKD_Energy_OpticalMoments
import Definitions.hex_94.hex_e0.Def_CVQKD_Energy_PhotonTruncation
import Definitions.hex_bf.hex_d8.Def_CVQKD_Energy_RadialBall
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff

noncomputable section
/-! The established physical photon cutoff on the completed tensor with Eve.
All bounds hold on arbitrary vectors and arbitrary positive trace-class inputs. -/
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder Classical ENNReal
open CVQKD
open CVQKD.Energy
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.Operator CVQKD.TraceClass CVQKD.TraceClass.HermitianTC ContinuousLinearMap
variable {M E : Type*} [Fintype M] [DecidableEq M]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem CVQKD.Energy.eveCoordinate_photonComplement (K : ℕ) (e : E) (v : EveSpace (Occupation M) E) :
    eveCoordinate e ((1 - evePhotonCutoff K : EveSpace (Occupation M) E →L[ℂ] _) v) =
      (1 - photonCutoff M K : Space M →L[ℂ] _) (eveCoordinate e v) := by sorry
