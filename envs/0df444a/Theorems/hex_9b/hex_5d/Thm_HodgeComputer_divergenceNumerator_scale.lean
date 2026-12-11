-- Prove2me | Theorems.hex_9b.hex_5d.Thm_HodgeComputer_divergenceNumerator_scale
-- name    : HodgeComputer.divergenceNumerator_scale
-- status  : Proved
-- author  : @karlmpac
-- created : 2026-12-11T12:09:11.334869+00:00
-- url     : https://prove2.me/theorems/9b5d7b22-e83f-5f66-b308-582bddc4b2c9
-- title:
--   Clearing a common factor rescales the divergence numerator quadratically
-- statement:
--   Let $z = (z_0, \ldots, z_n)$ and let $c, D$ be polynomials in the ambient ring $\mathbb{C}[z]$, with $N = (N_i)_{i=0}^{n}$ a vector of polynomials. The cleared divergence defect of the rational vector field $N/D$ is
--   $$\operatorname{divergenceNumerator}(D, N) = D \sum_i \partial_i N_i - \sum_i (\partial_i D)\, N_i,$$
--   the numerator of $\sum_i \partial_i (N_i / D)$ after clearing the common denominator $D^2$. Rescaling the denominator and every numerator component by the same polynomial $c$ multiplies it by $c^2$:
--   $$\operatorname{divergenceNumerator}(cD, cN) = c^2 \, \operatorname{divergenceNumerator}(D, N).$$
--   This says the cleared defect depends only on the rational vector field $N/D$, up to the expected quadratic change of clearing denominator, since $(cD)^2 = c^2 D^2$. It is the scaling law behind strict-form reductions of the hodge.computer certificate problem: when a strict certificate $v = M/\Delta$ is recast in a normal chart with denominator $(\partial_0 F)\Delta$ and numerator components $(\partial_0 F) M_i$, the cleared divergence defect of the chart datum equals $(\partial_0 F)^2$ times that of the strict datum. The instance-specific analogue for the four-plus-two residual instance appears in `HodgeComputer.FourPlusTwoResidual.coreCertificateFor_algebra`.
-- source:
--   General lemma for the hodge.computer certificate formalism (Prove2Me mission family: hodge.computer), extracted while reducing HodgeComputer.EightPlaneConfiguration.certificate_defect to its strict form. Cf. https://github.com/hodge-computer/sextics/blob/83fbf5c9a0afe9136ce4f1ed324d085a2c899bd0/docs/01-certificates.md, “One denominator and the normalized equations”.

import Definitions.hex_ad.hex_bd.Def_DiamondCertificate

set_option autoImplicit false
open HodgeComputer MvPolynomial

theorem HodgeComputer.divergenceNumerator_scale {n : ℕ} (c D : AmbientPoly n)
    (N : Fin (n + 1) → AmbientPoly n) :
    divergenceNumerator (c * D) (fun i => c * N i) = c ^ 2 * divergenceNumerator D N := by sorry
