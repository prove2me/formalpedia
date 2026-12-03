-- Prove2me | Theorems.hex_98.hex_c4.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindRes_kunnethProj13_of_artSys
-- name    : HodgeComputer.FourPlusTwoResidual.Proof.gysinBindRes_kunnethProj13_of_artSys
-- status  : Proved
-- author  : @benediamond
-- created : 2026-12-02T19:05:38.034154+00:00
-- url     : https://prove2.me/theorems/98c4da98-9802-5350-b86d-e51c6234fcc0
-- title:
--   HodgeComputer lemma: gysinBindRes kunnethProj13 of artSys
-- statement:
--   Formal theorem `HodgeComputer.FourPlusTwoResidual.Proof.gysinBindRes_kunnethProj13_of_artSys` in the `four-plus-two-residual` algebraic Čech–de Rham and Gauss–Manin Hodge certificate proof.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGysinBindRes.lean

import Definitions.hex_00.hex_f4.Def_HodgeComputerFPT_GysinBindGlobal_Class

open FptGysinClass FptPurityGlobal FptGysinBindAlg FptGysinBindP3 FptGysinBindGlobal

theorem HodgeComputer.FourPlusTwoResidual.Proof.gysinBindRes_kunnethProj13_of_artSys
    (S : ArtSysR1) (hf : S.f = gensArtR1) (hd : S.d = degsArt4)
    (heta : r1OneFormClass ((testNumR1P3 * S.A.det).coeff (diagExpP3 S.N)) ≠ 0) :
    kunnethProj13 prodDataCxTK ⟨curveCover2⟩ ⟨tkCover4⟩ hCxTK_cov gammaGlob_biEigen ≠ 0 := by
  sorry
